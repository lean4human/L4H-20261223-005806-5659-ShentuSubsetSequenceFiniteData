import Target
import Mathlib

open Finset

-- Recurrence for counts of subsets of the original indexed sequence.
theorem prefix_stable (seed n i : ℕ) (hi : i ≤ n) :
    subsetPrefix seed (n+1) i = subsetPrefix seed n i := by
  rw [subsetPrefix]
  simp [show i ≠ n+1 by omega]

theorem prefix_eq_of_le (seed n i : ℕ) (hi : i ≤ n) :
    subsetPrefix seed n i = subsetPrefix seed i i := by
  induction n with
  | zero =>
    have h0 : i = 0 := by omega
    subst i
    rfl
  | succ n ih =>
    by_cases h : i = n+1
    · subst i; rfl
    · have : i ≤ n := by omega
      rw [prefix_stable _ _ _ this, ih this]

theorem shentu_recurrence (n : ℕ) (hn : 3 < n) :
    shentu n = ((Finset.range (n-1)).powerset.filter
      (fun s => (∑ j ∈ s, shentu (j+1)) = n)).card := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have he : shentu (m+1) =
      ((Finset.range m).powerset.filter (fun s => (∑ j ∈ s, subsetPrefix 3 m (j+1)) = m+1)).card := by
    change subsetPrefix 3 (m+1) (m+1) = _
    rw [subsetPrefix]
    simp only [ite_true, show ¬m+1 ≤ 3 by omega, ite_false]
  rw [he, show m.succ-1=m by omega]
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    change ∑ j ∈ s, shentu (j+1) = m+1
    rw [← h.2]
    apply Finset.sum_congr rfl
    intro j hj
    symm
    exact prefix_eq_of_le 3 m (j+1) (by have := mem_range.mp (h.1 hj); omega)
  · intro h
    refine ⟨h.1, ?_⟩
    have ht : ∑ j ∈ s, shentu (j+1) = m+1 := h.2
    rw [← ht]
    apply Finset.sum_congr rfl
    intro j hj
    exact prefix_eq_of_le 3 m (j+1) (by have := mem_range.mp (h.1 hj); omega)

def subsetsWithSum (a : ℕ → ℕ) (n t : ℕ) : Finset (Finset ℕ) :=
  ((Finset.range n).powerset.filter (fun s => (∑ j ∈ s, a (j+1)) = t))

theorem shentu_eq_subsets (n : ℕ) (hn : 3 < n) :
    shentu n = (subsetsWithSum shentu (n-1) n).card :=
  shentu_recurrence n hn

theorem mem_subsetsWithSum {a : ℕ → ℕ} {n t : ℕ} {s : Finset ℕ} :
    s ∈ subsetsWithSum a n t ↔ s ⊆ Finset.range n ∧ ∑ j ∈ s, a (j+1) = t := by
  simp [subsetsWithSum]

theorem count_split (a : ℕ → ℕ) (n t : ℕ) :
    (subsetsWithSum a (n+1) t).card =
      (subsetsWithSum a n t).card +
        if a (n+1) ≤ t then
          (subsetsWithSum a n (t-a (n+1))).card else 0 := by
  classical
  let first := subsetsWithSum a n t
  let second := if a (n+1) ≤ t then
      (subsetsWithSum a n (t-a (n+1))).image (insert n) else ∅
  have hsplit : subsetsWithSum a (n+1) t = first ∪ second := by
    ext s
    rw [mem_subsetsWithSum]
    by_cases h : a (n+1) ≤ t
    · simp only [mem_union, second, ite_eq_left h, first, mem_subsetsWithSum, mem_image]
      constructor
      · intro hs
        by_cases hn : n ∈ s
        · right
          refine ⟨s.erase n, ⟨?_,?_⟩, insert_erase hn⟩
          · intro j hj
            have hjn := (mem_erase.mp hj).1
            have hlt := mem_range.mp (hs.1 (mem_of_mem_erase hj))
            exact mem_range.mpr (by omega)
          · have hsum := Finset.sum_erase_add (f := fun j => a (j+1)) s hn
            rw [hs.2] at hsum
            omega
        · left
          refine ⟨?_,hs.2⟩
          intro j hj
          have hlt := mem_range.mp (hs.1 hj)
          have hne : j ≠ n := fun he => hn (he ▸ hj)
          exact mem_range.mpr (by omega)
      · rintro (⟨hs,ht⟩|⟨s',⟨hs',ht⟩,rfl⟩)
        · exact ⟨hs.trans (range_mono (by omega)),ht⟩
        · have hn : n ∉ s' := fun hh => (by simpa using hs' hh)
          refine ⟨?_,?_⟩
          · intro j hj
            rcases mem_insert.mp hj with rfl|hj
            · simp
            · exact range_mono (by omega) (hs' hj)
          · rw [sum_insert hn,ht]
            omega
    · simp only [second, ite_eq_right h, union_empty, first, mem_subsetsWithSum]
      constructor
      · intro hs
        refine ⟨?_,hs.2⟩
        intro j hj
        have hlt := mem_range.mp (hs.1 hj)
        have jne : j ≠ n := by
          intro he
          have hab := single_le_sum (f := fun j => a (j+1)) (fun _ _ => Nat.zero_le _) (he ▸ hj)
          rw [hs.2] at hab
          exact h hab
        exact mem_range.mpr (by omega)
      · exact fun hs => ⟨hs.1.trans (range_mono (by omega)),hs.2⟩
  have hdis : Disjoint first second := by
    rw [Finset.disjoint_left]
    intro s hs ht
    have hnot : n ∉ s := fun h => by
      have hs' := (mem_subsetsWithSum.mp hs).1 h
      simp at hs'
    by_cases h : a (n+1) ≤ t
    · unfold second at ht
      rw [ite_eq_left h] at ht
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
      exact hnot (mem_insert_self _ _)
    · simp [second,h] at ht
  have hcard : second.card =
      if a (n+1) ≤ t then (subsetsWithSum a n (t-a (n+1))).card else 0 := by
    by_cases h : a (n+1) ≤ t
    · simp only [second, ite_eq_left h]
      apply Finset.card_image_of_injOn
      intro s hs u hu he
      have hns : n ∉ s := fun hh => by have := (mem_subsetsWithSum.mp hs).1 hh; simp at this
      have hnu : n ∉ u := fun hh => by have := (mem_subsetsWithSum.mp hu).1 hh; simp at this
      have hh := congrArg (fun x => x.erase n) he
      simpa [hns,hnu] using hh
    · simp [second,h]
  rw [hsplit, card_union_of_disjoint hdis, hcard]

-- Polynomial coefficient lists give a small, verified prefix of the sequence.
def shentuStep (weight : ℕ) (table : List ℕ) : List ℕ :=
  List.zipWith (· + ·) table (List.replicate weight 0 ++ table)

def shentuTable (limit : ℕ) : ℕ → List ℕ
  | 0 => 1 :: List.replicate limit 0
  | n+1 =>
    let table := shentuTable limit n
    let weight := if n+1 ≤ 3 then n+1 else table.getD (n+1) 0
    shentuStep weight table

def shentuFast (limit n : ℕ) : ℕ :=
  if n ≤ 3 then n else (shentuTable limit (n-1)).getD n 0

theorem shentuStep_length (weight : ℕ) (table : List ℕ) :
    (shentuStep weight table).length = table.length := by
  simp [shentuStep]

theorem shentuTable_length (limit n : ℕ) :
    (shentuTable limit n).length = limit+1 := by
  induction n with
  | zero => simp [shentuTable]
  | succ n ih => rw [shentuTable, shentuStep_length, ih]

theorem shentuStep_getD {weight i : ℕ} {table : List ℕ} (hi : i < table.length) :
    (shentuStep weight table).getD i 0 =
      table.getD i 0 + if weight ≤ i then table.getD (i-weight) 0 else 0 := by
  simp only [shentuStep, List.getD_eq_getElem?_getD, List.getElem?_zipWith,
    List.getElem?_append, List.length_replicate]
  by_cases h : i < weight
  · rw [ite_eq_left h, List.getElem?_replicate, ite_eq_left h, List.getElem?_eq_getElem hi,
      ite_eq_right (show ¬ weight ≤ i by omega)]
    rfl
  · rw [ite_eq_right h, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem (show i-weight < table.length by omega),
      ite_eq_left (show weight ≤ i by omega)]
    rfl

theorem shentu_seed {n : ℕ} (hn : n ≤ 3) : shentu n = n := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold shentu
    rw [subsetPrefix]
    simp [show n+1 ≤ 3 by omega]

theorem shentuTable_spec {limit n : ℕ} (hn : n ≤ limit) {i : ℕ} (hi : i ≤ limit) :
    (shentuTable limit n).getD i 0 = (subsetsWithSum shentu n i).card := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => simp [shentuTable, subsetsWithSum, Finset.filter_singleton]
    | succ i =>
      have hik : i < limit := by omega
      simp [shentuTable, subsetsWithSum, List.getD_eq_getElem?_getD, Finset.filter_singleton, hik]
  | succ n ih =>
    rw [shentuTable, shentuStep_getD (by rw [shentuTable_length]; omega), count_split]
    have hnl : n ≤ limit := by omega
    have hweight : (if n+1 ≤ 3 then n+1 else (shentuTable limit n).getD (n+1) 0) =
        shentu (n+1) := by
      split_ifs with h
      · exact (shentu_seed h).symm
      · rw [ih hnl hn, shentu_eq_subsets _ (by omega)]
        rfl
    rw [hweight, ih hnl hi]
    split_ifs
    · rw [ih hnl (by omega)]
    · rfl

theorem shentuFast_spec {limit n : ℕ} (hn : n ≤ limit) : shentuFast limit n = shentu n := by
  unfold shentuFast
  split_ifs with h
  · exact (shentu_seed h).symm
  · rw [shentuTable_spec (by omega) hn, shentu_eq_subsets _ (by omega)]

-- Terms larger than the requested degree leave its coefficient list unchanged.
def shentuTableStep (limit weight : ℕ) (table : List ℕ) : List ℕ :=
  if limit < weight then table else shentuStep weight table

def fastTable (limit : ℕ) : ℕ → List ℕ
  | 0 => 1 :: List.replicate limit 0
  | n+1 =>
    let table := fastTable limit n
    let weight := if n+1 ≤ 3 then n+1 else table.getD (n+1) 0
    shentuTableStep limit weight table

def fastValue (limit n : ℕ) : ℕ :=
  if n ≤ 3 then n else (fastTable limit (n-1)).getD n 0

theorem shentuTableStep_eq {limit weight : ℕ} {table : List ℕ}
    (hlen : table.length = limit+1) :
    shentuTableStep limit weight table = shentuStep weight table := by
  unfold shentuTableStep
  split_ifs with h
  · apply List.ext_getElem
    · rw [shentuStep_length]
    · intro i h1 h2
      have hie : i ≤ limit := by omega
      have hl : i < table.length := h1
      have hr : i < (shentuStep weight table).length := h2
      have he := shentuStep_getD (weight := weight) hl
      rw [ite_eq_right (by omega : ¬ weight ≤ i), add_zero] at he
      simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl,List.getElem?_eq_getElem hr] using he.symm
  · rfl

theorem fastTable_eq (limit n : ℕ) : fastTable limit n = shentuTable limit n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fastTable, shentuTable, ih, shentuTableStep_eq (shentuTable_length _ _)]

theorem fastValue_spec {limit n : ℕ} (hn : n ≤ limit) : fastValue limit n = shentu n := by
  unfold fastValue
  split_ifs with h
  · exact (shentu_seed h).symm
  · rw [fastTable_eq, shentuTable_spec (by omega) hn, shentu_eq_subsets _ (by omega)]

theorem fastValue_eq_shentu {limit n v : ℕ} (hn : n ≤ limit) (h : fastValue limit n = v) :
    shentu n = v := (fastValue_spec hn).symm.trans h

theorem shentu_value_100 : shentu 100 = 4925 :=
  fastValue_eq_shentu (limit := 100) (by decide) (by decide +kernel)

theorem shentu_value_141 : shentu 141 = 19941 :=
  fastValue_eq_shentu (limit := 141) (by decide) (by decide +kernel)

theorem shentu_value_142 : shentu 142 = 20559 :=
  fastValue_eq_shentu (limit := 142) (by decide) (by decide +kernel)

theorem shentu_value_200 : shentu 200 = 96740 :=
  fastValue_eq_shentu (limit := 200) (by decide) (by decide +kernel)

def shentuKnown142 (i : ℕ) : ℕ :=
  ([0,1,2,3,1,2,5,6,10,11,11,15,17,19,23,
        23,27,33,36,42,46,49,56,61,66,72,78,86,96,106,
        114,123,132,143,157,170,184,198,211,229,244,259,277,293,317,
        342,362,387,407,431,464,489,521,554,583,621,657,688,728,768,
        809,859,908,954,1006,1054,1104,1166,1224,1288,1355,1416,1490,1564,1631,
        1713,1786,1872,1972,2058,2155,2251,2342,2455,2561,2672,2799,2913,3042,3178,
        3302,3443,3589,3724,3887,4052,4213,4390,4559,4728,4925,5117,5315,5526,5728,
        5953,6186,6410,6652,6892,7139,7418,7683,7962,8255,8539,8844,9163,9474,9815,
        10153,10492,10867,11232,11612,12017,12396,12808,13253,13672,14136,14600,15049,15555,16061,
        16557,17099,17623,18172,18760,19336,19941,20559] : List ℕ).getD i 0

theorem shentu_prefix_certificate142 :
    ∀ i : Fin 143, shentuFast 142 i = shentuKnown142 i := by
  decide

theorem shentu_eq_known142 {i : ℕ} (hi : i ≤ 142) : shentu i = shentuKnown142 i := by
  rw [← shentuFast_spec hi]
  exact shentu_prefix_certificate142 ⟨i, by omega⟩

theorem shentu_finite_growth142 :
    ∀ n : ℕ, 8 ≤ n → n ≤ 142 → n < shentu n := by
  have ht : ∀ i : Fin 143, 8 ≤ i.val → i.val < shentuKnown142 i.val := by decide
  intro n hn hn'
  rw [shentu_eq_known142 hn']
  exact ht ⟨n,by omega⟩ hn

theorem shentu_finite_comparisons142 :
    ∀ n : ℕ, 1 ≤ n → n < 142 →
      (shentu (n+1) < shentu n ↔ n = 3) ∧
      (shentu (n+1) = shentu n ↔ n = 9 ∨ n = 14) := by
  have ht : ∀ i : Fin 142, 1 ≤ i.val →
      (shentuKnown142 (i.val+1) < shentuKnown142 i.val ↔ i.val=3) ∧
      (shentuKnown142 (i.val+1) = shentuKnown142 i.val ↔ i.val=9 ∨ i.val=14) := by decide
  intro n hn hn'
  rw [shentu_eq_known142 (by omega : n+1≤142), shentu_eq_known142 (by omega : n≤142)]
  exact ht ⟨n,hn'⟩ hn

theorem shentu_finite_threshold142 :
    ∀ n : ℕ, 1 ≤ n → n ≤ 142 → (shentu n ≤ 20000 ↔ n ≤ 141) := by
  have ht : ∀ i : Fin 143, 1 ≤ i.val → (shentuKnown142 i.val ≤ 20000 ↔ i.val≤141) := by decide
  intro n hn hn'
  rw [shentu_eq_known142 hn']
  exact ht ⟨n,by omega⟩ hn

theorem shentu_finite_ratio142 :
    ∀ n : ℕ, 78 ≤ n → n < 142 → 2 * shentu (n+1)^8 ≤ 3 * shentu n^8 := by
  have ht : ∀ i : Fin 142, 78 ≤ i.val → 2 * shentuKnown142 (i.val+1)^8 ≤ 3 * shentuKnown142 i.val^8 := by decide
  intro n hn hn'
  rw [shentu_eq_known142 (by omega : n+1≤142), shentu_eq_known142 (by omega : n≤142)]
  exact ht ⟨n,hn'⟩ hn

-- A radix larger than the total number of subsets prevents carries between coefficients.
def subsetCount (a : ℕ → ℕ) (n i : ℕ) : ℕ :=
  (subsetsWithSum a n i).card

theorem subsetCount_le (a : ℕ → ℕ) (n i : ℕ) :
    subsetCount a n i ≤ 2^n := by
  unfold subsetCount subsetsWithSum
  exact (card_filter_le _ _).trans (by simp)

theorem ofDigits_map_range (b : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    Nat.ofDigits b ((List.range n).map f) = ∑ i ∈ range n, f i * b^i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, Nat.ofDigits_append, ih, Finset.sum_range_succ]
    simp [mul_comm]

theorem packed_product_eq_digits (b : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    ∏ j ∈ range n, (1 + b ^ a (j+1)) =
      Nat.ofDigits b ((List.range ((∑ j ∈ range n, a (j+1))+1)).map (subsetCount a n)) := by
  let weight (s : Finset ℕ) := ∑ j ∈ s, a (j+1)
  have hmap : ∀ s ∈ (range n).powerset, weight s ∈ range (weight (range n)+1) := by
    intro s hs
    have hle : weight s ≤ weight (range n) := sum_le_sum_of_subset (mem_powerset.mp hs)
    exact mem_range.mpr (by omega)
  rw [ofDigits_map_range]
  change ∏ j ∈ range n, (1+b^a (j+1)) = ∑ i ∈ range (weight (range n)+1), subsetCount a n i * b^i
  calc
    _ = ∑ s ∈ (range n).powerset, b ^ weight s := by
      simp only [add_comm 1 (b ^ _), prod_add_one, Finset.prod_pow_eq_pow_sum, weight]
    _ = ∑ i ∈ range (weight (range n)+1), ∑ s ∈ (range n).powerset with weight s = i, b ^ weight s :=
      (sum_fiberwise_of_maps_to hmap _).symm
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      calc
        _ = ∑ s ∈ (range n).powerset with weight s = i, b^i := by
          apply sum_congr rfl
          intro s hs
          rw [(mem_filter.mp hs).2]
        _ = _ := by simp [subsetCount, subsetsWithSum, weight, sum_const, smul_eq_mul]

theorem packed_getD_ofDigits {b : ℕ} {l : List ℕ} (hb : 1 < b)
    (hd : ∀ v ∈ l, v < b) (i : ℕ) :
    Nat.ofDigits b l / b^i % b = l.getD i 0 := by
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop i (by omega) l hd, Nat.ofDigits_mod_eq_head!]
  have hhead : (l.drop i).head! = l.getD i 0 := by
    clear hd
    induction i generalizing l with
    | zero => cases l <;> rfl
    | succ i ih =>
      cases l with
      | nil => rfl
      | cons a l =>
        rw [List.drop_succ_cons, List.getD_cons_succ]
        exact ih
  rw [hhead]
  apply Nat.mod_eq_of_lt
  by_cases hi : i < l.length
  · have hm : l[i] ∈ l := List.getElem_mem hi
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hd _ hm
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : l.length ≤ i)]
    exact by simpa using (show 0 < b by omega)

theorem packed_product_digit {a : ℕ → ℕ} {b n i : ℕ} (hb : 2^n < b) :
    (∏ j ∈ range n, (1+b^a (j+1))) / b^i % b = subsetCount a n i := by
  have hbase : 1 < b := by
    have hp : 0 < 2^n := by positivity
    omega
  let total := ∑ j ∈ range n, a (j+1)
  rw [packed_product_eq_digits]
  change Nat.ofDigits b ((List.range (total+1)).map (subsetCount a n)) / b^i % b = _
  rw [packed_getD_ofDigits hbase (fun v hv => ?_) i]
  · by_cases hi : i ≤ total
    · simp [List.getD_eq_getElem?_getD, show i < total+1 by omega]
    · have he : subsetsWithSum a n i = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro s hs
        obtain ⟨hsub,hsum⟩ := mem_subsetsWithSum.mp hs
        have hh : ∑ j ∈ s, a (j+1) ≤ total := sum_le_sum_of_subset hsub
        omega
      simp [subsetCount, he, List.getD_eq_getElem?_getD, show ¬ i < total+1 by omega]
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hv
    exact (subsetCount_le _ _ _).trans_lt hb

def packedValue (a : ℕ → ℕ) (bits cap : ℕ) : ℕ → ℕ
  | 0 => 1 % (1 <<< (bits*cap))
  | n+1 =>
    let prev := packedValue a bits cap n
    let w := a (n+1)
    if cap ≤ w then prev
    else (prev + (prev <<< (bits*w))) % (1 <<< (bits*cap))

theorem packedValue_spec (a : ℕ → ℕ) (bits cap n : ℕ) :
    packedValue a bits cap n = (∏ j ∈ range n, (1 + (2^bits)^a (j+1))) % (2^bits)^cap := by
  induction n with
  | zero => simp [packedValue, Nat.shiftLeft_eq, pow_mul]
  | succ n ih =>
    rw [packedValue, ih, Finset.prod_range_succ]
    simp only [Nat.shiftLeft_eq, Nat.one_mul, pow_mul]
    by_cases hw : cap ≤ a (n+1)
    · rw [ite_eq_left hw]
      have hd : (2^bits)^cap ∣ (2^bits)^a (n+1) := pow_dvd_pow _ hw
      rw [Nat.mul_mod, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, add_zero, Nat.mod_mod, ← Nat.mul_mod]
      simp
    · rw [ite_eq_right hw, ← mul_one_add]
      rw [Nat.mul_mod, Nat.mod_mod]
      symm
      exact Nat.mul_mod _ _ _

theorem packedValue_digit {a : ℕ → ℕ} {bits cap n i : ℕ} (hbits : n < bits) (hi : i < cap) :
    (packedValue a bits cap n >>> (bits*i)) % (1 <<< bits) = subsetCount a n i := by
  rw [Nat.shiftRight_eq_div_pow, Nat.one_shiftLeft, pow_mul, packedValue_spec]
  let v := ∏ j ∈ range n, (1 + (2^bits)^a (j+1))
  have hmod : v % (2^bits)^cap % (2^bits)^(i+1) = v % (2^bits)^(i+1) :=
    Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega))
  rw [pow_succ] at hmod
  have hd := congrArg (fun x => x / (2^bits)^i) hmod
  simp only [Nat.mod_mul_right_div_self] at hd
  exact hd.trans (packed_product_digit (Nat.pow_lt_pow_right (by norm_num) hbits))

-- The radix product of the first 141 weights supplies every later coefficient through 20000.
def shentuPacked : ℕ := packedValue shentuKnown142 142 20001 141

def extractShentu (code i : ℕ) : ℕ :=
  (code >>> (142*i)) % (1 <<< 142)

def packedData (i : ℕ) : ℕ := extractShentu shentuPacked i

-- Divide the radix certificate into bounded blocks, discarding higher digits at each split.
def checkLocal (code i : ℕ) : Bool :=
  if 142 ≤ i ∧ i ≤ 20000 then
    decide (20000 < extractShentu code 0 ∧
      (i < 20000 → extractShentu code 0 < extractShentu code 1 ∧
        2 * extractShentu code 1^8 ≤ 3 * extractShentu code 0^8))
  else true

def compactRange (code start : ℕ) : ℕ → Bool
  | 0 => checkLocal code start
  | d+1 =>
    compactRange (code % (1 <<< (142*(2^d+1)))) start d &&
      compactRange (code >>> (142*2^d)) (start+2^d) d

theorem extract_reduce {code len i : ℕ} (hi : i < len) :
    extractShentu (code % (1 <<< (142*len))) i = extractShentu code i := by
  unfold extractShentu
  simp only [Nat.one_shiftLeft,Nat.shiftRight_eq_div_pow,pow_mul]
  have he : code % (2^142)^len % (2^142)^(i+1) = code % (2^142)^(i+1) :=
    Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega))
  rw [pow_succ (2^142) i] at he
  have hd := congrArg (fun x => x / (2^142)^i) he
  simpa only [Nat.mod_mul_right_div_self] using hd

theorem extract_shift (code k i : ℕ) :
    extractShentu (code >>> (142*k)) i = extractShentu code (k+i) := by
  unfold extractShentu
  simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add, Nat.mul_add]

theorem compactRange_spec {code start depth i : ℕ}
    (h : compactRange code start depth = true)
    (hl : start ≤ i) (hu : i < start + 2^depth) (hr : 142 ≤ i) (hr' : i ≤ 20000) :
    20000 < extractShentu code (i-start) ∧
      (i < 20000 → extractShentu code (i-start) < extractShentu code (i-start+1) ∧
        2 * extractShentu code (i-start+1)^8 ≤ 3 * extractShentu code (i-start)^8) := by
  induction depth generalizing code start with
  | zero =>
    have he : i = start := by simp at hu; omega
    rw [compactRange, checkLocal, ← he, ite_eq_left ⟨hr,hr'⟩] at h
    rw [he, Nat.sub_self, ← he]
    exact of_decide_eq_true h
  | succ d ih =>
    have hc := Bool.and_eq_true_iff.mp h
    by_cases hleft : i < start + 2^d
    · have hrec := ih hc.1 hl hleft
      rw [extract_reduce (by omega : i-start < 2^d+1),
          extract_reduce (by omega : i-start+1 < 2^d+1)] at hrec
      exact hrec
    · rw [pow_succ] at hu
      have hrec := ih hc.2 (by omega) (by omega)
      rw [extract_shift, extract_shift,
          show 2^d+(i-(start+2^d))=i-start by omega,
          show 2^d+(i-(start+2^d)+1)=i-start+1 by omega] at hrec
      exact hrec

theorem compact_check_all : compactRange shentuPacked 0 15 = true := by
  decide +kernel

theorem packedData_checks {i : ℕ} (hl : 142 ≤ i) (hu : i ≤ 20000) :
    20000 < packedData i ∧
      (i < 20000 → packedData i < packedData (i+1) ∧
        2 * packedData (i+1)^8 ≤ 3 * packedData i^8) := by
  simpa only [packedData, Nat.sub_zero] using
    compactRange_spec compact_check_all (i := i) (by omega) (by norm_num; omega) hl hu

theorem subsetCount_congr {a b : ℕ → ℕ} {n i : ℕ} (h : ∀ j, 1 ≤ j → j ≤ n → a j = b j) :
    subsetCount a n i = subsetCount b n i := by
  unfold subsetCount subsetsWithSum
  congr 1
  ext s
  simp only [mem_filter, mem_powerset]
  have he : s ⊆ range n → ∑ j ∈ s, a (j+1) = ∑ j ∈ s, b (j+1) := by
    intro hs
    apply Finset.sum_congr rfl
    intro j hj
    exact h (j+1) (by omega) (by have := mem_range.mp (hs hj); omega)
  exact ⟨fun hsa => ⟨hsa.1, by rw [← he hsa.1]; exact hsa.2⟩,
    fun hsb => ⟨hsb.1, by rw [he hsb.1]; exact hsb.2⟩⟩

theorem packedData_as_count {i : ℕ} (hi : i ≤ 20000) :
    packedData i = subsetCount shentu 141 i := by
  unfold packedData extractShentu shentuPacked
  rw [packedValue_digit (by omega : 141 < 142) (by omega : i < 20001)]
  exact subsetCount_congr (fun j _ hj => (shentu_eq_known142 (by omega)).symm)

theorem subsetCount_stays {n i : ℕ} (hn : 141 ≤ n) (hi : i ≤ 20000)
    (hw : ∀ k, 142 ≤ k → k ≤ n → 20000 < shentu k) :
    subsetCount shentu n i = subsetCount shentu 141 i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n+1=141
    · rw [h]
    · have hn' : 141 ≤ n := by omega
      unfold subsetCount
      rw [count_split, ite_eq_right (by have := hw (n+1) (by omega) (by omega); omega), add_zero]
      exact ih hn' (fun k hk hk' => hw k hk (by omega))

theorem shentu_eq_packed {i : ℕ} (hl : 142 ≤ i) (hu : i ≤ 20000) :
    shentu i = packedData i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [packedData_as_count hu, shentu_eq_subsets _ (by omega)]
    change subsetCount shentu (i-1) i = subsetCount shentu 141 i
    apply subsetCount_stays (by omega) hu
    intro k hk hk'
    rw [ih k (by omega) hk (by omega)]
    exact (packedData_checks hk (by omega)).1

-- Integer power comparisons imply strict bounds for the logarithmic ratios.
theorem ratio_power_log_enclosure {a b scale lo hi : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < scale)
    (hl : 2 ^ lo * b ^ scale < a ^ scale)
    (hu : a ^ scale < 2 ^ hi * b ^ scale) :
    (lo : ℝ) / scale < Real.log ((a : ℝ) / b) / Real.log 2 ∧
      Real.log ((a : ℝ) / b) / Real.log 2 < (hi : ℝ) / scale := by
  have harp : (0 : ℝ) < a := by exact_mod_cast ha
  have hbrp : (0 : ℝ) < b := by exact_mod_cast hb
  have hsp : (0 : ℝ) < scale := by exact_mod_cast hs
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq : 0 < (a : ℝ) / b := div_pos harp hbrp
  have hlow : (2 : ℝ) ^ lo < ((a : ℝ) / b) ^ scale := by
    rw [div_pow, lt_div_iff₀ (pow_pos hbrp _)]
    exact_mod_cast hl
  have hhigh : ((a : ℝ) / b) ^ scale < (2 : ℝ) ^ hi := by
    rw [div_pow, div_lt_iff₀ (pow_pos hbrp _)]
    exact_mod_cast hu
  have hlow' := Real.log_lt_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) hlow
  have hhigh' := Real.log_lt_log (pow_pos hq _) hhigh
  rw [Real.log_pow, Real.log_pow] at hlow' hhigh'
  constructor
  · apply (lt_div_iff₀ hlog2).2
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ hsp).2
    simpa [mul_comm] using hlow'
  · apply (div_lt_iff₀ hlog2).2
    rw [div_mul_eq_mul_div]
    apply (lt_div_iff₀ hsp).2
    simpa [mul_comm] using hhigh'

theorem ratio_power_rounded_log {a b value : ℕ}
    (ha : 0 < a) (hb : 0 < b)
    (hl : 2 ^ (2*value-1) * b ^ 2000 < a ^ 2000)
    (hu : a ^ 2000 < 2 ^ (2*value+1) * b ^ 2000)
    (hv : 1 ≤ value) :
    |Real.log ((a : ℝ) / b) / Real.log 2 - value / 1000| < 1 / 2000 := by
  obtain ⟨hl',hu'⟩ := ratio_power_log_enclosure ha hb (by norm_num : 0 < (2000 : ℕ)) hl hu
  rw [abs_lt]
  push_cast [Nat.cast_sub (by omega : 1 ≤ 2*value)] at hl' hu'
  constructor <;> linarith

def ratioLowerCheck (a b scale lo : ℕ) : Bool :=
  decide (2 ^ lo * b ^ scale < a ^ scale)

def ratioUpperCheck (a b scale hi : ℕ) : Bool :=
  decide (a ^ scale < 2 ^ hi * b ^ scale)

theorem ratioRounded_of_checks {a b value : ℕ} (ha : 0 < a) (hb : 0 < b) (hv : 1 ≤ value)
    (hl : ratioLowerCheck a b 2000 (2*value-1) = true)
    (hu : ratioUpperCheck a b 2000 (2*value+1) = true) :
    |Real.log ((a : ℝ) / b) / Real.log 2 - value / 1000| < 1 / 2000 := by
  exact ratio_power_rounded_log ha hb (of_decide_eq_true hl) (of_decide_eq_true hu) hv

theorem shentu_log_100_lower : ratioLowerCheck 96740 4925 2000 8591 = true := by
  decide +kernel

theorem shentu_log_100_upper : ratioUpperCheck 96740 4925 2000 8593 = true := by
  decide +kernel

theorem shentu_log_100_value :
    |Real.log ((96740 : ℝ) / 4925) / Real.log 2 - 4296 / 1000| < 1 / 2000 := by
  exact ratioRounded_of_checks (a := 96740) (b := 4925) (value := 4296)
    (by decide) (by decide) (by decide)
    shentu_log_100_lower shentu_log_100_upper

theorem shentu_log_1000_lower : ratioLowerCheck 255210237674 1242916780 2000 15363 = true := by
  decide +kernel

theorem shentu_log_1000_upper : ratioUpperCheck 255210237674 1242916780 2000 15365 = true := by
  decide +kernel

theorem shentu_log_1000_value :
    |Real.log ((255210237674 : ℝ) / 1242916780) / Real.log 2 - 7682 / 1000| < 1 / 2000 := by
  exact ratioRounded_of_checks (a := 255210237674) (b := 1242916780) (value := 7682)
    (by decide) (by decide) (by decide)
    shentu_log_1000_lower shentu_log_1000_upper

theorem shentu_log_10000_lower : ratioLowerCheck 7587013479331014034192 1745593036604555297 2000 24171 = true := by
  decide +kernel

theorem shentu_log_10000_upper : ratioUpperCheck 7587013479331014034192 1745593036604555297 2000 24173 = true := by
  decide +kernel

theorem shentu_log_10000_value :
    |Real.log ((7587013479331014034192 : ℝ) / 1745593036604555297) / Real.log 2 - 12086 / 1000| < 1 / 2000 := by
  exact ratioRounded_of_checks (a := 7587013479331014034192) (b := 1745593036604555297) (value := 12086)
    (by decide) (by decide) (by decide)
    shentu_log_10000_lower shentu_log_10000_upper

theorem shentu_list59 :
    (List.range 59).map (fun i => shentu (i+1)) =
      [1,2,3,1,2,5,6,10,11,11,15,17,19,23,23,27,33,36,42,46,49,56,61,66,72,
       78,86,96,106,114,123,132,143,157,170,184,198,211,229,244,259,277,293,
       317,342,362,387,407,431,464,489,521,554,583,621,657,688,728,768] := by
  have he : (List.range 59).map (fun i => shentu (i+1)) =
      (List.range 59).map (fun i => shentuKnown142 (i+1)) := by
    apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    exact shentu_eq_known142 (by omega)
  rw [he]
  decide

theorem shentu_value_9 : shentu 9 = 11 := by
  rw [shentu_eq_known142 (by omega)]
  decide

theorem shentu_value_14 : shentu 14 = 23 := by
  rw [shentu_eq_known142 (by omega)]
  decide

theorem shentu_value_78 : shentu 78 = 1972 := by
  rw [shentu_eq_known142 (by omega)]
  decide

theorem shentu_value_79 : shentu 79 = 2058 := by
  rw [shentu_eq_known142 (by omega)]
  decide

theorem shentu_ratio79 : |(shentu 79 : ℝ) / shentu 78 - 1044 / 1000| < 1 / 2000 := by
  rw [shentu_value_79, shentu_value_78]
  norm_num

theorem shentu_log100 : |doubleLog 100 - 4296 / 1000| < 1 / 2000 := by
  unfold doubleLog
  rw [show 2*100=200 by decide, shentu_value_100, shentu_value_200]
  exact shentu_log_100_value

theorem packed_to_shentu {n v : ℕ} (hl : 142 ≤ n) (hu : n ≤ 20000) (h : packedData n = v) :
    shentu n = v := (shentu_eq_packed hl hu).trans h

theorem shentu_value_1000 : shentu 1000 = 1242916780 :=
  packed_to_shentu (by decide) (by decide) (by decide +kernel)

theorem shentu_value_2000 : shentu 2000 = 255210237674 :=
  packed_to_shentu (by decide) (by decide) (by decide +kernel)

theorem shentu_value_10000 : shentu 10000 = 1745593036604555297 :=
  packed_to_shentu (by decide) (by decide) (by decide +kernel)

theorem shentu_value_19999 : shentu 19999 = 7582147525859362534870 :=
  packed_to_shentu (by decide) (by decide) (by decide +kernel)

theorem shentu_value_20000 : shentu 20000 = 7587013479331014034192 :=
  packed_to_shentu (by decide) (by decide) (by decide +kernel)

theorem shentu_ratio20000 : |(shentu 20000 : ℝ) / shentu 19999 - 10006 / 10000| < 1 / 20000 := by
  rw [shentu_value_20000,shentu_value_19999]
  norm_num

theorem shentu_log1000 : |doubleLog 1000 - 7682 / 1000| < 1 / 2000 := by
  unfold doubleLog
  rw [show 2*1000 = 2000 by decide, shentu_value_1000, shentu_value_2000]
  exact shentu_log_1000_value

theorem shentu_log10000 : |doubleLog 10000 - 12086 / 1000| < 1 / 2000 := by
  unfold doubleLog
  rw [show 2*10000 = 20000 by decide, shentu_value_10000, shentu_value_20000]
  exact shentu_log_10000_value

theorem shentu_growth_until20000 (k : ℕ) (hk : 8 ≤ k) (hk' : k ≤ 20000) :
    k < shentu k := by
  by_cases h : k ≤ 142
  · exact shentu_finite_growth142 k hk h
  · rw [shentu_eq_packed (by omega) hk']
    have hle := (packedData_checks (i := k) (by omega) hk').1
    omega

theorem shentu_threshold_until20000 (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 20000) :
    shentu k ≤ 20000 ↔ k ≤ 141 := by
  by_cases h : k ≤ 142
  · exact shentu_finite_threshold142 k hk h
  · rw [shentu_eq_packed (by omega) hk']
    have hle := (packedData_checks (i := k) (by omega) hk').1
    omega

theorem shentu_comparisons_until20000 (k : ℕ) (hk : 1 ≤ k) (hk' : k < 20000) :
    (shentu (k+1) < shentu k ↔ k = 3) ∧
    (shentu (k+1) = shentu k ↔ k = 9 ∨ k = 14) := by
  by_cases h : k < 142
  · exact shentu_finite_comparisons142 k hk h
  · rw [shentu_eq_packed (by omega : 142 ≤ k+1) (by omega : k+1 ≤ 20000),
      shentu_eq_packed (by omega : 142 ≤ k) (by omega : k ≤ 20000)]
    have hlt := ((packedData_checks (i := k) (by omega) (by omega)).2 hk').1
    omega

theorem shentu_ratio_until20000 (k : ℕ) (hk : 78 ≤ k) (hk' : k < 20000) :
    2 * shentu (k+1)^8 ≤ 3 * shentu k^8 := by
  by_cases h : k < 142
  · exact shentu_finite_ratio142 k hk h
  · rw [shentu_eq_packed (by omega : 142 ≤ k+1) (by omega : k+1 ≤ 20000),
      shentu_eq_packed (by omega : 142 ≤ k) (by omega : k ≤ 20000)]
    exact ((packedData_checks (i := k) (by omega) (by omega)).2 hk').2

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨shentu_list59, shentu_growth_until20000, shentu_threshold_until20000,
    shentu_value_141, shentu_value_142, ?_, ?_, shentu_value_9, shentu_value_14,
    shentu_value_78, shentu_ratio_until20000, shentu_ratio79, shentu_ratio20000,
    shentu_log100, shentu_log1000, shentu_log10000⟩
  · intro k hk hk'
    exact (shentu_comparisons_until20000 k hk hk').1
  · intro k hk hk'
    exact (shentu_comparisons_until20000 k hk hk').2
