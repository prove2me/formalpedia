-- Prove2me | solution 1 for MultidimBFM.theorem_8_1
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:27:37.375452+00:00
-- url     : https://prove2.me/submissions/29d07495-ec4b-4dd4-8efe-5e16b7d79dca

import Mathlib
import Definitions.hex_97.hex_52.Def_MultidimBFM_Oracles
open MultidimBFM
open Finset SantaClausNSW.MaxMin

open Classical Filter
set_option maxHeartbeats 1400000

private abbrev Item (m : ℕ) := Fin (m * 128)
private abbrev Word (m : ℕ) := Fin m → Fin 128
private abbrev Basket (m : ℕ) := Finset (Item m)

variable {m : ℕ}

private def cell (i : Fin m) (j : Fin 128) : Item m := finProdFinEquiv (i,j)
private def row (S : Basket m) (i : Fin m) := univ.filter fun j => cell i j ∈ S
private def hits (x : Word m) (S : Basket m) := univ.filter fun i => cell i (x i) ∈ S
private def collisions (S : Basket m) := ∑ i, (row S i).card / 2
private def costN (S : Basket m) := S.card + m * collisions S
private def unitOwner (m : ℕ) : Item m → Fin 1 := fun _ => 0
private noncomputable def reports (m : ℕ) : Profile (m * 128) 1 := fun _ S => costN (m := m) S
private def heightN (S : Basket m) := univ.sup (fun i => min 3 (row S i).card)
private def baseN (S : Basket m) := 4 * m * heightN S
private def secretN (x : Word m) (S : Basket m) := max (baseN S) (10 * (hits x S).card)
private noncomputable def realVal (f : Basket m → ℕ) : CostFn (m * 128) := fun S => f S

private theorem inRow (S : Basket m) (i) (j) : j ∈ row S i ↔ cell i j ∈ S := by simp [row]
private theorem inHits (x : Word m) (S : Basket m) (i) : i ∈ hits x S ↔ cell i (x i) ∈ S := by
  simp [hits]
private theorem rowUnion (S T : Basket m) (i) : row (S ∪ T) i = row S i ∪ row T i := by
  ext; simp [inRow]
private theorem hitCount (x : Word m) (S : Basket m) : (hits x S).card ≤ m :=
  (card_le_univ _).trans_eq (Fintype.card_fin _)
private theorem hitCount' (x : Word m) (S : Basket m) : (hits x S).card ≤ S.card := by
  have hin : Function.Injective (fun i => cell i (x i)) := fun _ _ h =>
    (Prod.mk.inj (finProdFinEquiv.injective h)).1
  rw [← card_image_of_injective (hits x S) hin]
  apply card_le_card
  exact image_subset_iff.mpr fun i hi => (inHits _ _ _).mp hi

private theorem groupAll (i : Fin 1) : G (unitOwner m) i = univ := by
  ext e; simp [G, Subsingleton.elim (unitOwner m e) i]
private theorem totalN (S : Basket m) : totalCost (unitOwner m) (reports m) S = costN S := by
  simp [totalCost, reports, groupAll]

private theorem costValid (i : Fin 1) : IsCostFn (unitOwner m) i (reports m i) ∧
    IsSuperadditive (reports m i) := by
  refine ⟨⟨fun S => by rw [groupAll, inter_univ], ?_, ?_⟩, ?_⟩
  · simp [reports, costN, collisions, row]
  · intro S T h
    have hc : collisions (m := m) S ≤ collisions T := by
      apply sum_le_sum
      intro j _
      exact Nat.div_le_div_right (card_le_card (fun j hj => (inRow T _ j).mpr (h ((inRow S _ j).mp hj))))
    exact Nat.cast_le.mpr (Nat.add_le_add (card_le_card h) (Nat.mul_le_mul_left _ hc))
  · intro S T h
    have hc : collisions (m := m) S + collisions T ≤ collisions (S ∪ T) := by
      unfold collisions
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro j _
      have hd : Disjoint (row S j) (row T j) := disjoint_left.mpr fun _ ha hb =>
        disjoint_left.mp h ((inRow _ _ _).mp ha) ((inRow _ _ _).mp hb)
      rw [rowUnion, card_union_of_disjoint hd]
      omega
    change (costN (m := m) S : ℝ) + costN T ≤ costN (S ∪ T)
    rw [← Nat.cast_add, Nat.cast_le, costN, costN, costN, card_union_of_disjoint h]
    have hh := Nat.mul_le_mul_left m hc
    rw [mul_add] at hh
    omega

private theorem heightLe (S : Basket m) : heightN S ≤ 3 :=
  Finset.sup_le_iff.mpr fun _ _ => min_le_left _ _
private theorem rowLe (S : Basket m) (i : Fin m) : min 3 (row S i).card ≤ heightN S :=
  le_sup (f := fun j => min 3 (row S j).card) (mem_univ i)

private theorem subVal (x : Word m) : IsSubadditive (realVal (secretN x)) := by
  intro S T
  have hs : heightN (m := m) (S ∪ T) ≤ heightN S + heightN T := by
    apply Finset.sup_le_iff.mpr
    intro i _
    rw [rowUnion]
    have h1 := rowLe (m := m) S i
    have h2 := rowLe (m := m) T i
    have h3 := card_union_le (row S i) (row T i)
    omega
  have hb := Nat.mul_le_mul_left (4 * m) hs
  rw [mul_add] at hb
  have hu : hits x (S ∪ T) = hits x S ∪ hits x T := by ext; simp [inHits]
  have hh := card_union_le (hits x S) (hits x T)
  unfold realVal secretN baseN
  rw [← Nat.cast_add, Nat.cast_le, hu]
  omega

private def guess (x : Word m) : Basket m := univ.image (fun i => cell i (x i))

private theorem highOpt (x : Word m) : (10 : ℝ) * m ≤
    optAlg (unitOwner m) (realVal (secretN x)) m (reports m) := by
  have he (i) : row (guess x) i = {x i} := by
    ext j
    simp [inRow, guess, cell, eq_comm]
  have hcost : costN (guess x) ≤ m := by
    have hc : (guess x).card ≤ m := card_image_le.trans (by simp)
    simpa [costN, collisions, he] using hc
  let F := univ.filter fun S => totalCost (unitOwner m) (reports m) S ≤ m
  have hm : guess x ∈ F := mem_filter.mpr ⟨mem_univ _, by rw [totalN]; exact_mod_cast hcost⟩
  have hh : hits x (guess x) = univ := by
    ext i; simp only [inHits, mem_univ, iff_true]
    exact mem_image_of_mem _ (mem_univ i)
  rw [optAlg, fmax, dif_pos (show F.Nonempty from ⟨_, hm⟩)]
  refine le_trans ?_ (le_sup' (realVal (secretN x)) hm)
  simp [realVal, secretN, hh]

private theorem affordable (S : Basket m) (h : costN S ≤ m) : baseN S ≤ 4 * m := by
  have hle : heightN S ≤ 1 := by
    apply Finset.sup_le_iff.mpr
    intro i _
    by_contra! hnot
    have hc : 1 ≤ collisions S := by
      exact le_trans (by omega : 1 ≤ (row S i).card / 2)
        (single_le_sum (f := fun j => (row S j).card / 2) (fun _ _ => Nat.zero_le _) (mem_univ i))
    have hm := Nat.mul_le_mul_left m hc
    have hn : 0 < S.card := by
      obtain ⟨j, hj⟩ := card_pos.mp (by omega : 0 < (row S i).card)
      exact card_pos.mpr ⟨cell i j, (inRow S i j).mp hj⟩
    unfold costN at h
    omega
  simpa [baseN] using Nat.mul_le_mul_left (4 * m) hle

private def Safe (x : Word m) (A : Basket m) :=
  (∃ i, 3 ≤ (row A i).card) ∨ 3 * (hits x A).card ≤ m

private theorem highBase (A : Basket m) (i) (hi : 3 ≤ (row A i).card) : 12 * m ≤ baseN A := by
  have h := rowLe A i
  rw [min_eq_left hi] at h
  unfold baseN
  nlinarith

private theorem safeValue (x : Word m) (A : Basket m) (ha : Safe x A) : secretN x A = baseN A := by
  apply max_eq_left
  rcases ha with ⟨i,hi⟩ | h
  · have hb := highBase A i hi
    have hx := hitCount x A
    omega
  · by_cases hn : (hits x A).Nonempty
    · obtain ⟨i, hi⟩ := hn
      have hp : 0 < (row A i).card := card_pos.mpr
        ⟨x i, (inRow _ _ _).mpr ((inHits _ _ _).mp hi)⟩
      have hh := rowLe A i
      have h1 : 1 ≤ heightN A := by omega
      unfold baseN
      nlinarith
    · simp [not_nonempty_iff_eq_empty.mp hn]

private theorem triple (A : Basket m) (i) (hi : 3 ≤ (row A i).card) :
    ∃ D ⊆ A, costN D = m + 3 ∧ 12 * m ≤ baseN D := by
  obtain ⟨J, hJ, hcard⟩ := exists_subset_card_eq hi
  let D := J.image (cell i)
  have hd : D ⊆ A := image_subset_iff.mpr fun j hj => (inRow A i j).mp (hJ hj)
  have he : row D i = J := by ext; simp [inRow, D, cell]
  have hnone (l) (hl : l ≠ i) : row D l = ∅ := by ext; simp [inRow, D, cell, hl, Ne.symm hl]
  have hin : Function.Injective (cell i) := fun _ _ h => (Prod.mk.inj (finProdFinEquiv.injective h)).2
  have hsize : D.card = 3 := (card_image_of_injective J hin).trans hcard
  have hc : collisions D = 1 := by
    rw [collisions, sum_eq_single i]
    · rw [he, hcard]
    · intro j _ hj; simp [hnone j hj]
    · simp
  exact ⟨D, hd, by rw [costN, hsize, hc]; omega, highBase D i (by rw [he, hcard])⟩

private def IsBest (f : Basket m → ℕ) (κ : ℚ) (A D : Basket m) :=
  D ⊆ A ∧ ∀ T, T ⊆ A → (f T : ℝ) - κ * costN T ≤ (f D : ℝ) - κ * costN D

private theorem hasBest (f : Basket m → ℕ) (κ : ℚ) (A : Basket m) : ∃ D, IsBest f κ A D := by
  obtain ⟨D, hd, he⟩ := exists_max_image A.powerset
    (fun T => (f T : ℝ) - κ * costN T) ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  exact ⟨D, mem_powerset.mp hd, fun T ht => he T (mem_powerset.mpr ht)⟩
private noncomputable def best8 (f : Basket m → ℕ) (κ : ℚ) (A : Basket m) := (hasBest f κ A).choose
private theorem best8_spec (f : Basket m → ℕ) (κ : ℚ) (A : Basket m) :
    IsBest f κ A (best8 f κ A) := (hasBest f κ A).choose_spec

private theorem safeBest (hm : 15 ≤ m) (x : Word m) (κ : ℚ) (hκ : 0 ≤ κ)
    (A : Basket m) (ha : Safe x A) : IsBest (secretN x) κ A (best8 baseN κ A) := by
  let D := best8 baseN κ A
  have hd : IsBest baseN κ A D := best8_spec _ _ _
  refine ⟨hd.1, ?_⟩
  intro T hT
  have hdv : (baseN D : ℝ) ≤ secretN x D := by exact_mod_cast le_max_left (baseN D) (10 * (hits x D).card)
  by_cases hs : Safe x T
  · rw [safeValue x T hs]
    exact (hd.2 T hT).trans (sub_le_sub hdv le_rfl)
  have hh : ∃ i, 3 ≤ (row A i).card := by
    rcases ha with h | h
    · exact h
    · have hx : hits x T ⊆ hits x A := fun i hi => (inHits _ _ _).mpr (hT ((inHits _ _ _).mp hi))
      exact False.elim (hs (.inr (le_trans (Nat.mul_le_mul_left 3 (card_le_card hx)) h)))
  obtain ⟨i,hi⟩ := hh
  obtain ⟨U, hu, hcu, hvu⟩ := triple A i hi
  have hκ' : 0 ≤ (κ : ℝ) := by exact_mod_cast hκ
  have ht : ((hits x T).card : ℝ) ≤ costN T := by
    exact_mod_cast (hitCount' x T).trans (Nat.le_add_right T.card (m * collisions T))
  have htm : ((hits x T).card : ℝ) ≤ m := by exact_mod_cast hitCount x T
  refine le_trans ?_ (sub_le_sub hdv (le_refl ((κ : ℝ) * costN D)))
  rw [secretN, Nat.cast_max, ← max_sub_sub_right]
  refine max_le (hd.2 T hT) ?_
  push_cast
  rcases le_total (κ : ℝ) 10 with hl | hl
  · apply le_trans _ (hd.2 U hu)
    have hv : 12 * (m : ℝ) ≤ baseN U := by exact_mod_cast hvu
    have hm' : 15 ≤ (m : ℝ) := by exact_mod_cast hm
    rw [hcu]; push_cast
    nlinarith only [hv, hm', hl, mul_le_mul_of_nonneg_left ht hκ',
      mul_le_mul_of_nonneg_left htm (sub_nonneg.mpr hl)]
  · apply le_trans _ (hd.2 ∅ (empty_subset _))
    have hc0 : costN (m := m) ∅ = 0 := by simp [costN, collisions, row]
    rw [hc0, Nat.cast_zero, mul_zero, sub_zero]
    have hzero : 0 ≤ (baseN (m := m) ∅ : ℝ) := by positivity
    nlinarith only [hzero, mul_le_mul_of_nonneg_left ht hκ',
      mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ ((hits x T).card : ℝ))]

private def decode8 (m : ℕ) (l : List ℚ) : Basket m :=
  decSetAt (m * 128) (if l.head? = some 1 then l.drop 1 else l.drop 2) 0

private theorem decodeEnc (A : Basket m) : decSetAt (m * 128) (encSet A) 0 = A := by
  ext e
  have he : e.val < (encSet A).length := by simp [encSet]
  simp only [decSetAt, mem_filter, mem_univ, true_and, zero_add, List.getD_eq_getElem _ _ he]
  by_cases h : e ∈ A <;> simp [encSet, h]

private noncomputable def oracle8 (f : Basket m → ℕ) : Oracle := fun l =>
  let A := decode8 m l
  if l.head? = some 0 then encSet (best8 f (l.getD 1 0) A)
  else if l.head? = some 1 then [(f A : ℚ)] else [(costN A : ℚ)]

private noncomputable def secretOracle (x : Word m) : Oracle := fun l =>
  if Safe x (decode8 m l) then oracle8 (m := m) baseN l else oracle8 (secretN x) l

private theorem correct8 (hm : 15 ≤ m) (x : Word m) :
    IsInstanceOracle (unitOwner m) (realVal (secretN x)) (reports m) (secretOracle x) := by
  have hd (q : ℚ) (A : Basket m) : decode8 m (0 :: q :: encSet A) = A := by
    simpa [decode8] using decodeEnc A
  have hv (A : Basket m) : decode8 m (1 :: encSet A) = A := by simpa [decode8] using decodeEnc A
  have hc (q : ℚ) (A : Basket m) : decode8 m (2 :: q :: encSet A) = A := by
    simpa [decode8] using decodeEnc A
  refine ⟨?_, ?_, ?_⟩
  · intro κ A hk
    by_cases h : Safe x A
    · have hh := safeBest hm x κ hk A h
      refine ⟨_, ?_, hh.1, ?_⟩
      · simp [secretOracle, hd, h, oracle8]
      · intro T ht
        rw [totalN, totalN]; exact hh.2 T ht
    · have hh := best8_spec (secretN x) κ A
      refine ⟨_, ?_, hh.1, ?_⟩
      · simp [secretOracle, hd, h, oracle8]
      · intro T ht
        rw [totalN, totalN]; exact hh.2 T ht
  · intro S
    refine ⟨(secretN x S : ℚ), ?_, by simp [realVal]⟩
    by_cases h : Safe x S
    · simp [secretOracle, hv, h, oracle8, safeValue x S h]
    · simp [secretOracle, hv, h, oracle8]
  · intro i S
    refine ⟨(costN S : ℚ), ?_, by simp [reports]⟩
    by_cases h : Safe x S <;> simp [secretOracle, hc, h, oracle8]

private theorem oneQuery (P : Program) (O : Oracle) (s : State) :
    ∃ q, ∀ O' : Oracle, O' q = O q → step P O' s = step P O s := by
  let q := match P.getD s.pc Instr.halt with
    | .query _ j l => readList s.mem ⌊s.mem j⌋ (⌊s.mem l⌋).toNat
    | _ => []
  refine ⟨q, ?_⟩
  intro O' hq
  unfold step stepWith
  by_cases hh : s.halted = true
  · rw [if_pos hh, if_pos hh]
  rw [if_neg hh, if_neg hh]
  cases h : P.getD s.pc Instr.halt <;> try rfl
  simp only [q, h] at hq
  simp only [hq]

private theorem trace8 (P : Program) (O : Oracle) (b : ℕ) (s : State) :
    ∃ (z : State) (Q : Finset (List ℚ)), Q.card ≤ b ∧ ∀ O' : Oracle,
      (∀ q ∈ Q, O' q = O q) → z ∈ (run P O' b s).support := by
  induction b generalizing s with
  | zero => exact ⟨s, ∅, le_rfl, fun _ _ => by simp [run, runWith]⟩
  | succ b ih =>
    obtain ⟨q, hq⟩ := oneQuery P O s
    obtain ⟨u, hu⟩ := (step P O s).support_nonempty
    obtain ⟨z, Q, hQ, hz⟩ := ih u
    refine ⟨z, insert q Q, (card_insert_le _ _).trans (Nat.succ_le_succ hQ), ?_⟩
    intro O' h
    rw [run, runWith, hq O' (h q (mem_insert_self _ _))]
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨u, hu, hz O' fun r hr => h r (mem_insert_of_mem hr)⟩

private noncomputable def weight8 (A : Basket m) (x : Word m) :=
  if ∃ i, 3 ≤ (row A i).card then 0 else (64 : ℕ) ^ (hits x A).card

private theorem sumWeight (A : Basket m) : (∑ x, weight8 A x) ≤ 256 ^ m := by
  by_cases h : ∃ i, 3 ≤ (row A i).card
  · simp [weight8, h]
  let d := fun i j => if cell i j ∈ A then (64 : ℕ) else 1
  have hd (x : Word m) : weight8 A x = ∏ i, d i (x i) := by
    simp only [weight8, if_neg h, d, ← prod_filter, hits, prod_const]
  have hi (i : Fin m) : (∑ j, d i j) ≤ 256 := by
    have hh : (row A i).card ≤ 2 := by by_contra! hc; exact h ⟨i, by omega⟩
    have he (j) : d i j = 1 + (if cell i j ∈ A then 63 else 0) := by
      unfold d; split <;> norm_num
    simp_rw [he]
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_univ, Fintype.card_fin]
    change 128 • (1 : ℕ) + (row A i).card • 63 ≤ 256
    simp only [smul_eq_mul]; omega
  simp_rw [hd]
  rw [← Fintype.prod_sum d]
  simpa only [prod_const, card_univ, Fintype.card_fin] using
    prod_le_prod' (s := univ) (fun i _ => hi i)

private theorem hide (F : Finset (Basket m)) (hf : F.card < 2 ^ m) :
    ∃ x : Word m, ∀ A ∈ F, Safe x A := by
  by_contra! h
  have hx (x : Word m) : 4 ^ m ≤ ∑ A ∈ F, weight8 A x := by
    obtain ⟨A,ha,hbad⟩ := h x
    have hn : ¬ ∃ i, 3 ≤ (row A i).card := fun ht => hbad (.inl ht)
    have hh : m < 3 * (hits x A).card := lt_of_not_ge fun h' => hbad (.inr h')
    refine le_trans ?_ (single_le_sum (f := fun A => weight8 A x) (fun _ _ => Nat.zero_le _) ha)
    rw [weight8, if_neg hn, show 64 = (4 : ℕ)^3 by decide, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hh.le
  have hlow := sum_le_sum (s := univ) (fun x _ => hx x)
  rw [sum_comm] at hlow
  have ht := hlow.trans (sum_le_sum (fun A _ => sumWeight A))
  rw [sum_const, sum_const, card_univ, smul_eq_mul, smul_eq_mul] at ht
  have hw : Fintype.card (Word m) = 128 ^ m := by simp [Word]
  rw [hw, ← mul_pow] at ht
  have hu := Nat.mul_lt_mul_of_pos_right hf (by positivity : 0 < 256 ^ m)
  rw [← mul_pow] at hu
  exact (lt_irrefl _ (ht.trans_lt hu))

private def sig8 (m : ℕ) := 1000 * m^2
private def data8 (m : ℕ) := optAlgInput (unitOwner m) (sig8 m) m
private def size8 (m : ℕ) := instSize (sig8 m) (data8 m)

private theorem bits (a : ℕ) : bitSizeQ a ≤ a + 1 := by
  simp only [bitSizeQ, Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast]
  exact Nat.add_le_add (Nat.size_le.mpr a.lt_two_pow_self) (by decide)

private theorem rational8 (hm : 15 ≤ m) (x : Word m) :
    IsRatInstance (sig8 m) (realVal (secretN x)) (reports m) := by
  have bound (n : ℕ) (hn : n ≤ 128 * m + 128 * m^2) : IsRatBounded (sig8 m) (n : ℝ) := by
    refine ⟨(n : ℚ), by simp, (bits n).trans ?_⟩
    unfold sig8; nlinarith
  constructor
  · intro S
    apply bound
    have hh := heightLe S
    have hh' := hitCount x S
    unfold secretN baseN
    apply max_le <;> nlinarith
  · intro i S
    apply bound
    have hcard : S.card ≤ m * 128 := (card_le_univ _).trans_eq (Fintype.card_fin _)
    have hc : collisions (m := m) S ≤ m * 128 := by
      have he (i) : (row (m := m) S i).card / 2 ≤ 128 :=
        (Nat.div_le_self _ _).trans ((card_le_univ _).trans_eq (Fintype.card_fin _))
      simpa [collisions] using sum_le_sum (s := univ) (fun i _ => he i)
    unfold costN
    nlinarith [Nat.mul_le_mul_left m hc]

private theorem dataBound (m : ℕ) (hm : 15 ≤ m) : size8 m ≤ 5000 * m^2 := by
  have he : data8 m = [(↑(m*128 : ℕ) : ℚ),1,↑(sig8 m)] ++
      List.replicate (m * 128) (0 : ℚ) ++ [(m : ℚ)] := by
    simp [data8, optAlgInput, headerInput, unitOwner, List.ofFn_const]
  have hb0 : bitSizeQ 0 = 1 := by decide
  have hb1 : bitSizeQ 1 = 2 := by decide
  unfold size8 instSize listBits
  rw [he]
  simp only [List.map_append, List.sum_append, List.length_append, List.length_cons,
    List.length_nil, List.length_replicate, List.map_cons, List.map_nil, List.map_replicate,
    List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, hb0, hb1]
  have h1 := bits (m*128)
  have h2 := bits (sig8 m)
  have h3 := bits m
  unfold sig8 at *
  nlinarith

private theorem poly8 (p : Polynomial ℕ) : ∃ C d : ℕ, ∀ m : ℕ, 15 ≤ m →
    p.eval (size8 m) ≤ C * m ^ d := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨C,d,hC⟩ := hp
    obtain ⟨D,e,hD⟩ := hq
    refine ⟨C+D,d+e,fun m hm => ?_⟩
    rw [Polynomial.eval_add, add_mul]
    exact Nat.add_le_add ((hC m hm).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) (by omega)))) ((hD m hm).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) (by omega))))
  | monomial d a =>
    refine ⟨a * 5000 ^ d,2*d,fun m hm => ?_⟩
    rw [Polynomial.eval_monomial, pow_mul, mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (dataBound m hm) _)

private theorem large8 (p : Polynomial ℕ) : ∃ m : ℕ, 15 ≤ m ∧ p.eval (size8 m) + 2 < 2 ^ m := by
  obtain ⟨C,d,h⟩ := poly8 p
  have ht := tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2)
  have he := ht.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (C + 2)))
  obtain ⟨m,hm,he'⟩ := ((eventually_ge_atTop 15).and he).exists
  refine ⟨m, hm, ?_⟩
  have hnat : (C + 2) * m^d < 2^m := by
    have hx := (div_lt_div_iff₀ (by positivity) (by positivity)).mp he'
    rw [one_mul, mul_comm] at hx
    exact_mod_cast hx
  have h1 : 1 ≤ m^d := Nat.one_le_pow _ _ (by omega)
  nlinarith [h m hm]

theorem solution : ¬ (∀ (ε : ℝ) (hε : 0 < ε),
    ∃ P : Program, IsDeterministic P ∧ ∃ p : Polynomial ℕ,
      ∀ (n k : ℕ) (owner : Fin n → Fin k) (σ : ℕ) (v : Finset (Fin n) → ℝ) (c : Profile n k)
        (B : ℚ) (O : Oracle),
        (∀ S, 0 ≤ v S) → IsSubadditive v →
        (∀ i, IsCostFn owner i (c i) ∧ IsSuperadditive (c i)) → 0 < B →
        IsRatInstance σ v c → IsInstanceOracle owner v c O →
        HaltsWithin P O (optAlgInput owner σ B) (p.eval (instSize σ (optAlgInput owner σ B))) ∧
        AllOutputs P O (optAlgInput owner σ B) (p.eval (instSize σ (optAlgInput owner σ B)))
          (fun l => totalCost owner c (decSetAt n l 0) ≤ (B : ℝ) ∧
            optAlg owner v (B : ℝ) c ≤ (2 + ε) * v (decSetAt n l 0))) := by
  intro h
  obtain ⟨P, _, p, runOK⟩ := h (1 / 4) (by norm_num)
  obtain ⟨m, hm, hbudget⟩ := large8 p
  let b := p.eval (size8 m)
  let O := oracle8 (m := m) baseN
  obtain ⟨z,Q,hQ,hz⟩ := trace8 P O (b+1) (initState (data8 m))
  let T : Basket m := decSetAt (m * 128) (outList z.mem) 0
  let F := insert T (Q.image (decode8 m))
  have hF : F.card < 2^m := by
    have h1 : F.card ≤ (Q.image (decode8 m)).card + 1 := card_insert_le _ _
    have h2 : (Q.image (decode8 m)).card ≤ Q.card := card_image_le
    change b + 2 < 2^m at hbudget
    omega
  obtain ⟨x, hx⟩ := hide F hF
  have agree (q) (hq : q ∈ Q) : secretOracle x q = O q := by
    exact if_pos (hx _ (mem_insert_of_mem (mem_image_of_mem _ hq)))
  have hs := hz _ agree
  have hm' : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
  have hrun := runOK (m * 128) 1 (unitOwner m) (sig8 m) (realVal (secretN x)) (reports m)
    (m : ℚ) (secretOracle x) (fun S => Nat.cast_nonneg _) (subVal x) (costValid (m := m)) hm'
    (rational8 hm x) (correct8 hm x)
  obtain ⟨hc,hv⟩ := hrun.2 z hs
  change totalCost (unitOwner m) (reports m) T ≤ ((m : ℚ) : ℝ) at hc
  rw [totalN] at hc
  have hcost : costN T ≤ m := by exact_mod_cast hc
  have hlow : realVal (secretN x) T ≤ 4 * (m : ℝ) := by
    rw [realVal, safeValue x T (hx _ (mem_insert_self _ _))]
    exact_mod_cast affordable T hcost
  change optAlg (unitOwner m) (realVal (secretN x)) ((m : ℚ) : ℝ) (reports m) ≤
    (2 + 1 / 4) * realVal (secretN x) T at hv
  rw [Rat.cast_natCast] at hv
  have hpos : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  linarith [highOpt x]
