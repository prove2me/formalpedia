-- Prove2me | solution 1 for GaussianCubicFibers.exact_initial_counts
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-12T13:14:42.87681+00:00
-- url     : https://prove2.me/submissions/f605f2cb-ed71-4db7-9838-e3b948fa0878

import Mathlib

open Finset
open scoped Classical

namespace GaussianCubicFibers

variable {K : Type*} [Field K]

private def step (x : K) : K := (x ^ 3 + 3 * x) / 2

private def auxiliary (x : K) : K := x ^ 3 - 3 * x - 4

private theorem root_ne_zero {i : K} (hi : i ^ 2 = -1) : i ≠ 0 := by
  rintro rfl
  simp at hi

private theorem step_odd (x : K) : step (-x) = -step x := by
  unfold step
  ring

private theorem twice_step (h2 : (2 : K) ≠ 0) (x : K) :
    2 * step x = x ^ 3 + 3 * x := by
  unfold step
  field_simp

private theorem step_sub_factor (h2 : (2 : K) ≠ 0) {i : K} (hi : i ^ 2 = -1) (x : K) :
    2 * (step x - i) = (x - i) ^ 2 * (x + 2 * i) := by
  rw [mul_sub, twice_step h2]
  linear_combination (3 * x - 2 * i) * hi

private theorem step_eq_root_iff (h2 : (2 : K) ≠ 0) {i : K} (hi : i ^ 2 = -1) (x : K) :
    step x = i ↔ x = i ∨ x = -(2 * i) := by
  have h := step_sub_factor h2 hi x
  rw [← sub_eq_zero, ← mul_right_inj' h2, mul_zero, h, mul_eq_zero,
    pow_eq_zero_iff two_ne_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

private theorem square_eq_neg_one_iff {x i : K} (hi : i ^ 2 = -1) :
    x ^ 2 = -1 ↔ x = i ∨ x = -i := by
  rw [← hi, sq, sq, mul_self_eq_mul_self_iff]

/-- The first pullback of the roots of `X²+1` under `(X³+3X)/2`. -/
private theorem step_sq_eq_neg_one_iff (h2 : (2 : K) ≠ 0) {i : K} (hi : i ^ 2 = -1) (x : K) :
    step x ^ 2 = -1 ↔ x = i ∨ x = -i ∨ x = 2 * i ∨ x = -(2 * i) := by
  rw [square_eq_neg_one_iff hi, step_eq_root_iff h2 hi]
  have hn : (-i) ^ 2 = -1 := by simpa using hi
  rw [step_eq_root_iff h2 hn]
  simp only [mul_neg, neg_neg]
  tauto

/-- Under the substitution `x = i u`, the fiber over `-2i` is a monic cubic. -/
private theorem step_mul_eq_neg_twice_iff (h2 : (2 : K) ≠ 0) {i : K} (hi : i ^ 2 = -1) (u : K) :
    step (i * u) = -(2 * i) ↔ auxiliary u = 0 := by
  have hi0 := root_ne_zero hi
  have hh : 2 * (step (i * u) + 2 * i) = -i * auxiliary u := by
    rw [mul_add, twice_step h2]
    unfold auxiliary
    linear_combination i * u ^ 3 * hi
  rw [← add_eq_zero_iff_eq_neg, ← mul_right_inj' h2, mul_zero, hh,
    mul_eq_zero, or_iff_right (neg_ne_zero.mpr hi0)]

private theorem auxiliary_factor {a : K} (ha : auxiliary a = 0) (x : K) :
    auxiliary x = (x - a) * (x * x + a * x + (a * a - 3)) := by
  unfold auxiliary at *
  linear_combination ha

private theorem auxiliary_root_sq_ne_one (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    {a : K} (ha : auxiliary a = 0) : a ^ 2 ≠ 1 := by
  intro hs
  have ha1 : a = 1 ∨ a = -1 := by
    rw [sq, show (1 : K) = 1 * 1 by simp, mul_self_eq_mul_self_iff] at hs
    exact hs
  rcases ha1 with rfl | rfl
  · unfold auxiliary at ha
    have hz : (2 : K) * 3 = 0 := by linear_combination -ha
    exact (mul_ne_zero h2 h3) hz
  · unfold auxiliary at ha
    exact h2 (by linear_combination -ha)

private theorem square_discrim (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    {i : K} (hi : i ^ 2 = -1) {a : K} (ha : auxiliary a = 0) :
    ∃ s : K, s ≠ 0 ∧ discrim 1 a (a * a - 3) = s * s := by
  have hd : (3 : K) * (a ^ 2 - 1) ≠ 0 :=
    mul_ne_zero h3 (sub_ne_zero.mpr (auxiliary_root_sq_ne_one h2 h3 ha))
  have h18 : (18 : K) ≠ 0 := by
    rw [show (18 : K) = 2 * 3 * 3 by ring]
    exact mul_ne_zero (mul_ne_zero h2 h3) h3
  let s := 18 * i / (3 * (a ^ 2 - 1))
  refine ⟨s, div_ne_zero (mul_ne_zero h18 (root_ne_zero hi)) hd, ?_⟩
  dsimp [s]
  rw [div_mul_div_comm]
  apply (eq_div_iff (mul_ne_zero hd hd)).2
  unfold discrim auxiliary at *
  linear_combination (-27 * (a ^ 3 - 3 * a + 4)) * ha - 324 * hi

private theorem aux_root_distinct (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    {a : K} (ha : auxiliary a = 0) :
    a * a + a * a + (a * a - 3) ≠ 0 := by
  have hd : (3 : K) * (a ^ 2 - 1) ≠ 0 :=
    mul_ne_zero h3 (sub_ne_zero.mpr (auxiliary_root_sq_ne_one h2 h3 ha))
  convert hd using 1; ring

/-- If the field contains a square root of `-1` and has characteristic other than
two or three, `X³−3X−4` has zero or three distinct roots. -/
private theorem auxiliary_root_count [Fintype K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    {i : K} (hi : i ^ 2 = -1) :
    let roots := univ.filter (fun x : K => auxiliary x = 0)
    roots.card = 0 ∨ roots.card = 3 := by
  classical
  let : NeZero (2 : K) := ⟨h2⟩
  dsimp only
  by_cases h : ∃ a : K, auxiliary a = 0
  · obtain ⟨a, ha⟩ := h
    obtain ⟨s, hs, hs_sq⟩ := square_discrim h2 h3 hi ha
    let b := (-a + s) / 2
    let c := (-a - s) / 2
    have hquad (x : K) :
        x * x + a * x + (a * a - 3) = 0 ↔ x = b ∨ x = c := by
      simpa [b, c] using quadratic_eq_zero_iff (x := x) (one_ne_zero : (1 : K) ≠ 0) hs_sq
    have ha_ne := aux_root_distinct h2 h3 ha
    have hab : a ≠ b := fun he => ha_ne ((hquad a).mpr (Or.inl he))
    have hac : a ≠ c := fun he => ha_ne ((hquad a).mpr (Or.inr he))
    have hbc : b ≠ c := by
      intro he
      apply hs
      dsimp [b, c] at he
      apply (mul_left_cancel₀ h2 : (2:K) * s = 2 * 0 → s = 0)
      rw [div_left_inj' h2] at he
      linear_combination he
    have heq : (univ.filter (fun x : K => auxiliary x = 0)) = {a, b, c} := by
      ext x
      simp [auxiliary_factor ha, sub_eq_zero, hquad]
    right
    rw [heq, card_insert_of_notMem (by simp [hab, hac]),
      card_insert_of_notMem (by simp [hbc]), card_singleton]
  · left
    apply Finset.card_eq_zero.mpr
    ext x
    simp [show auxiliary x ≠ 0 from fun hx => h ⟨x, hx⟩]

private theorem twice_root_ne_abs (h3 : (3 : K) ≠ 0) {i : K} (hi : i ^ 2 = -1) :
    2 * i ≠ i ∧ 2 * i ≠ -i ∧ -(2 * i) ≠ i ∧ -(2 * i) ≠ -i := by
  have hi0 := root_ne_zero hi
  have h3i := mul_ne_zero h3 hi0
  exact ⟨(fun h => hi0 (by linear_combination h)),
    (fun h => h3i (by linear_combination h)),
    (fun h => h3i (by linear_combination -h)),
    (fun h => hi0 (by linear_combination -h))⟩

/-- The initial Gaussian roots are distinct in characteristic other than two. -/
private theorem initial_root_count [Fintype K] (h2 : (2 : K) ≠ 0) {i : K} (hi : i ^ 2 = -1) :
    (univ.filter (fun x : K => x ^ 2 = -1)).card = 2 := by
  classical
  have h2i := mul_ne_zero h2 (root_ne_zero hi)
  have hn : i ≠ -i := fun h => h2i (by linear_combination h)
  have heq : (univ.filter (fun x : K => x ^ 2 = -1)) = {i, -i} := by
    ext x
    simp [square_eq_neg_one_iff hi]
  rw [heq, card_insert_of_notMem (by simp [hn]), card_singleton]

/-- The first pullback has four distinct roots in characteristic other than two or three. -/
private theorem first_root_count [Fintype K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    {i : K} (hi : i ^ 2 = -1) :
    (univ.filter (fun x : K => step x ^ 2 = -1)).card = 4 := by
  classical
  have hi0 := root_ne_zero hi
  have h2i := mul_ne_zero h2 hi0
  have h4i := mul_ne_zero h2 h2i
  have h0 : i ≠ -i := fun h => h2i (by linear_combination h)
  have h1 : 2 * i ≠ -(2 * i) := fun h => h4i (by linear_combination h)
  obtain ⟨h2', h3', h4', h5'⟩ := twice_root_ne_abs h3 hi
  have heq : (univ.filter (fun x : K => step x ^ 2 = -1)) = {i, -i, 2 * i, -(2 * i)} := by
    ext x
    simp [step_sq_eq_neg_one_iff h2 hi]
  rw [heq, card_insert_of_notMem (by simp [h0, Ne.symm h2', Ne.symm h4']),
    card_insert_of_notMem (by simp [Ne.symm h3', Ne.symm h5']),
    card_insert_of_notMem (by simp [h1]), card_singleton]

private theorem step_fiber_sign (x i : K) :
    step (-x) = 2 * i ↔ step x = -(2 * i) := by
  rw [step_odd, neg_eq_iff_eq_neg]

private theorem card_neg_twice_fiber [Fintype K] (h2 : (2 : K) ≠ 0)
    {i : K} (hi : i ^ 2 = -1) :
    (univ.filter (fun x : K => auxiliary x = 0)).card =
      (univ.filter (fun x : K => step x = -(2 * i))).card := by
  classical
  have hi0 := root_ne_zero hi
  refine card_bij' (fun x _ => i * x) (fun x _ => i⁻¹ * x) ?_ ?_ ?_ ?_
  · intro x hx
    simpa only [mem_filter, mem_univ, true_and, step_mul_eq_neg_twice_iff h2 hi] using hx
  · intro x hx
    simp only [mem_filter, mem_univ, true_and]
    rw [← step_mul_eq_neg_twice_iff h2 hi, mul_inv_cancel_left₀ hi0]
    simpa using hx
  · intro x hx
    exact inv_mul_cancel_left₀ hi0 x
  · intro x hx
    exact mul_inv_cancel_left₀ hi0 x

private theorem card_twice_fibers_eq [Fintype K] (i : K) :
    (univ.filter (fun x : K => step x = -(2 * i))).card =
      (univ.filter (fun x : K => step x = 2 * i)).card := by
  classical
  refine card_bij' (fun x _ => -x) (fun x _ => -x) ?_ ?_ ?_ ?_
  · intro x hx
    simpa only [mem_filter, mem_univ, true_and, step_fiber_sign] using hx
  · intro x hx
    simpa only [mem_filter, mem_univ, true_and, step_odd, neg_inj] using hx
  · intro x hx
    exact neg_neg x
  · intro x hx
    exact neg_neg x

/-- The second pullback has four roots plus twice the number of roots of the auxiliary cubic. -/
private theorem second_root_count [Fintype K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    {i : K} (hi : i ^ 2 = -1) :
    (univ.filter (fun x : K => step (step x) ^ 2 = -1)).card =
      4 + 2 * (univ.filter (fun x : K => auxiliary x = 0)).card := by
  classical
  let A := univ.filter (fun x : K => step x ^ 2 = -1)
  let B := univ.filter (fun x : K => step x = -(2 * i))
  let C := univ.filter (fun x : K => step x = 2 * i)
  have heq : univ.filter (fun x : K => step (step x) ^ 2 = -1) = A ∪ (B ∪ C) := by
    ext x
    simp only [A, B, C, mem_filter, mem_union, mem_univ, true_and]
    rw [step_sq_eq_neg_one_iff h2 hi, square_eq_neg_one_iff hi]
    tauto
  obtain ⟨h1, h2', h3', h4'⟩ := twice_root_ne_abs h3 hi
  have h2i := mul_ne_zero h2 (root_ne_zero hi)
  have hn : -(2 * i) ≠ 2 * i := fun h =>
    mul_ne_zero h2 h2i (by linear_combination -h)
  have hAB : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun x ha hb => ?_
    simp only [A, B, mem_filter, mem_univ, true_and, square_eq_neg_one_iff hi] at ha hb
    rw [hb] at ha
    exact ha.elim h3' h4'
  have hAC : Disjoint A C := by
    refine Finset.disjoint_left.mpr fun x ha hc => ?_
    simp only [A, C, mem_filter, mem_univ, true_and, square_eq_neg_one_iff hi] at ha hc
    rw [hc] at ha
    exact ha.elim h1 h2'
  have hBC : Disjoint B C := by
    refine Finset.disjoint_left.mpr fun x hb hc => ?_
    simp only [B, C, mem_filter, mem_univ, true_and] at hb hc
    exact hn (hb.symm.trans hc)
  have hA : A.card = 4 := first_root_count h2 h3 hi
  have hB : B.card = (univ.filter (fun x : K => auxiliary x = 0)).card :=
    (card_neg_twice_fiber h2 hi).symm
  have hC : C.card = B.card := (card_twice_fibers_eq i).symm
  rw [heq, card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hAB, hAC⟩),
    card_union_of_disjoint hBC, hA, hC, hB]
  omega

/-- If the auxiliary cubic has no root, subsequent pullbacks stabilize at the first one. -/
private theorem stable_pullback (h2 : (2 : K) ≠ 0) {i : K} (hi : i ^ 2 = -1)
    (hn : ∀ u : K, auxiliary u ≠ 0) (k : ℕ) (x : K) :
    (step^[k + 1] x) ^ 2 = -1 ↔ step x ^ 2 = -1 := by
  have hi0 := root_ne_zero hi
  have hb (y : K) : step y ≠ -(2 * i) := by
    intro h
    apply hn (i⁻¹ * y)
    rw [← step_mul_eq_neg_twice_iff h2 hi, mul_inv_cancel_left₀ hi0, h]
  have hc (y : K) : step y ≠ 2 * i := fun h =>
    hb (-y) (by rwa [step_odd, neg_inj])
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    apply (ih (step x)).trans
    rw [step_sq_eq_neg_one_iff h2 hi, square_eq_neg_one_iff hi]
    exact ⟨fun h => by tauto, fun h => by tauto⟩

/-- Exact initial fiber sizes and a stability criterion for the Gaussian critical-fixed
cubic over finite fields of characteristic other than two and three. -/
private theorem exact_initial_counts [Fintype K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (i : K) (hi : i ^ 2 = -1) :
    let R : ℕ → ℕ := fun k => (univ.filter (fun x : K => (step^[k] x) ^ 2 = -1)).card
    let c := (univ.filter (fun x : K => auxiliary x = 0)).card
    R 0 = 2 ∧ R 1 = 4 ∧ R 2 = 4 + 2 * c ∧ (c = 0 ∨ c = 3) ∧
      (c = 0 → ∀ k : ℕ, R (k + 1) = 4) := by
  classical
  dsimp only
  refine ⟨?_, ?_, ?_, auxiliary_root_count h2 h3 hi, ?_⟩
  · have heq : (univ.filter (fun x : K => (step^[0] x) ^ 2 = -1)) =
        univ.filter (fun x : K => x ^ 2 = -1) := by
      ext x
      constructor
      · intro hx
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
      · intro hx
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
    rw [heq, initial_root_count h2 hi]
  · simpa only [Function.iterate_one] using first_root_count h2 h3 hi
  · have heq : (univ.filter (fun x : K => (step^[2] x) ^ 2 = -1)) =
        univ.filter (fun x : K => step (step x) ^ 2 = -1) := by
      ext x
      rfl
    rw [heq, second_root_count h2 h3 hi]
  · intro h k
    have hnone (u : K) : auxiliary u ≠ 0 := by
      intro hu
      have hm : u ∈ univ.filter (fun x : K => auxiliary x = 0) := by simp [hu]
      rw [Finset.card_eq_zero.mp h] at hm
      exact Finset.notMem_empty u hm
    have heq : (univ.filter (fun x : K => (step^[k+1] x) ^ 2 = -1)) =
        univ.filter (fun x : K => step x ^ 2 = -1) := by
      ext x
      simp only [mem_filter, mem_univ, true_and]
      exact stable_pullback h2 hi hnone k x
    rw [heq, first_root_count h2 h3 hi]

end GaussianCubicFibers

theorem solution {K : Type*} [Field K] [Fintype K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (i : K) (hi : i ^ 2 = -1) :
    let f : K → K := fun x => (x ^ 3 + 3 * x) / 2
    let R : ℕ → ℕ := fun k => (Finset.univ.filter (fun x : K => (f^[k] x) ^ 2 = -1)).card
    let c := (Finset.univ.filter (fun x : K => x ^ 3 - 3 * x - 4 = 0)).card
    R 0 = 2 ∧ R 1 = 4 ∧ R 2 = 4 + 2 * c ∧ (c = 0 ∨ c = 3) ∧
      (c = 0 → ∀ k : ℕ, R (k + 1) = 4) := by
  exact GaussianCubicFibers.exact_initial_counts h2 h3 i hi
