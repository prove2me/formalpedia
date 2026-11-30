-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.coordination_kkt_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T22:58:32.62045+00:00
-- url     : https://prove2.me/submissions/defd4f61-ad4c-44bf-8fab-5452d819b7c4

import Mathlib
import Definitions.hex_52.hex_d8.Def_NetworkEquilibriumCLS_LinearNash_Games

open NetworkEquilibriumCLS.LinearNash Finset

namespace KIAux

theorem E_affine {N : ℕ} (G : Coordination N) (x : Fin N → ℝ) (i a b : Fin N) (hab : a ≠ b)
    (t : ℝ) :
    edgeExpectation G (Function.update x i t) a b =
      (1 - t) * edgeExpectation G (Function.update x i 0) a b +
        t * edgeExpectation G (Function.update x i 1) a b := by
  by_cases ha : a = i
  · subst ha
    have hb : b ≠ a := fun h => hab h.symm
    simp only [edgeExpectation, Function.update_self, Function.update_of_ne hb]
    ring
  · by_cases hb : b = i
    · subst hb
      simp only [edgeExpectation, Function.update_self, Function.update_of_ne ha]
      ring
    · simp only [edgeExpectation, Function.update_of_ne ha, Function.update_of_ne hb]
      ring

theorem util_affine {N : ℕ} (G : Coordination N) (x : Fin N → ℝ) (i : Fin N) (t : ℝ) :
    coordinationUtility G (Function.update x i t) i =
      (1 - t) * coordinationUtility G (Function.update x i 0) i +
        t * coordinationUtility G (Function.update x i 1) i := by
  unfold coordinationUtility
  rw [sum_congr rfl (fun j hj => E_affine G x i i j (ne_of_lt (mem_filter.1 hj).2.1) t),
    sum_congr rfl (fun j hj => E_affine G x i j i (ne_of_lt (mem_filter.1 hj).2.1) t)]
  simp only [sum_add_distrib, ← mul_sum]
  ring

theorem pot_affine {N : ℕ} (G : Coordination N) (x : Fin N → ℝ) (i : Fin N) (t : ℝ) :
    coordinationPotential G (Function.update x i t) =
      (1 - t) * coordinationPotential G (Function.update x i 0) +
        t * coordinationPotential G (Function.update x i 1) := by
  unfold coordinationPotential
  rw [sum_congr rfl (fun a _ => sum_congr rfl
    (fun b hb => E_affine G x i a b (ne_of_lt (mem_filter.1 hb).2.1) t))]
  simp only [sum_add_distrib, ← mul_sum]

theorem pot_slope {N : ℕ} (G : Coordination N) (x : Fin N → ℝ) (i : Fin N) :
    coordinationPotential G (Function.update x i 1) - coordinationPotential G (Function.update x i 0) =
      coordinationUtility G (Function.update x i 1) i -
        coordinationUtility G (Function.update x i 0) i := by
  set D : Fin N → Fin N → ℝ := fun a b =>
    edgeExpectation G (Function.update x i 1) a b - edgeExpectation G (Function.update x i 0) a b
    with hD
  have hD0 : ∀ a b, a ≠ i → b ≠ i → D a b = 0 := by
    intro a b ha hb
    simp only [hD, edgeExpectation, Function.update_of_ne ha, Function.update_of_ne hb]; ring
  have lhs : coordinationPotential G (Function.update x i 1) -
      coordinationPotential G (Function.update x i 0) =
      ∑ a, ∑ b ∈ univ.filter (fun j => a < j ∧ G.edge a j = true), D a b := by
    unfold coordinationPotential; simp only [hD, sum_sub_distrib]
  have rhs : coordinationUtility G (Function.update x i 1) i -
      coordinationUtility G (Function.update x i 0) i =
      (∑ b ∈ univ.filter (fun j => i < j ∧ G.edge i j = true), D i b) +
      ∑ a ∈ univ.filter (fun j => j < i ∧ G.edge j i = true), D a i := by
    unfold coordinationUtility; simp only [hD, sum_sub_distrib]; ring
  rw [lhs, rhs, ← add_sum_erase _ _ (mem_univ i)]
  congr 1
  have : ∀ a ∈ (univ : Finset (Fin N)).erase i,
      ∑ b ∈ univ.filter (fun j => a < j ∧ G.edge a j = true), D a b =
        if a < i ∧ G.edge a i = true then D a i else 0 := by
    intro a ha
    have hai : a ≠ i := ne_of_mem_erase ha
    split_ifs with h
    · rw [sum_eq_single_of_mem i (by simp [h])]
      intro b _ hbi; exact hD0 a b hai hbi
    · apply sum_eq_zero
      intro b hb
      by_cases hbi : b = i
      · subst hbi; exact absurd (mem_filter.1 hb).2 h
      · exact hD0 a b hai hbi
  rw [sum_congr rfl this, ← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext a; simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro h; exact ⟨ne_of_lt h.1, h⟩

end KIAux

open KIAux in
theorem solution :
    ∀ (N : ℕ), 0 < N → ∀ (G : Coordination N),
    ∀ x : Fin N → ℝ, InCube x →
      (CoordinationNash G x ↔ FunctionKKT (fun z => -coordinationPotential G z) x) := by
  intro N _ G x hx
  -- partial derivative
  have hpart : ∀ i, coordinatePartial (fun z => -coordinationPotential G z) x i =
      -(coordinationUtility G (Function.update x i 1) i -
        coordinationUtility G (Function.update x i 0) i) := by
    intro i
    set P0 := coordinationPotential G (Function.update x i 0)
    set P1 := coordinationPotential G (Function.update x i 1)
    have hf : (fun t => -coordinationPotential G (Function.update x i t)) =
        fun t => -P0 + t * (P0 - P1) := by
      funext t; rw [pot_affine]; ring
    unfold coordinatePartial
    rw [hf]
    have hd : HasDerivAt (fun t : ℝ => -P0 + t * (P0 - P1)) (1 * (P0 - P1)) (x i) :=
      ((hasDerivAt_id (x i)).mul_const (P0 - P1)).const_add (-P0)
    rw [hd.deriv, ← pot_slope]; ring
  have hux : ∀ i, coordinationUtility G x i =
      (1 - x i) * coordinationUtility G (Function.update x i 0) i +
        x i * coordinationUtility G (Function.update x i 1) i := by
    intro i
    have := util_affine G x i (x i)
    rwa [Function.update_eq_self] at this
  unfold CoordinationNash FunctionKKT BoxSigns
  simp only [hpart]
  constructor
  · rintro ⟨_, hN⟩
    refine ⟨hx, fun i => ?_⟩
    have h1 := hN i true
    have h0 := hN i false
    simp only [if_true, Bool.false_eq_true, if_false] at h1 h0
    rw [hux i] at h1 h0
    have := hx i
    constructor
    · intro hpos; nlinarith
    · intro hlt; nlinarith
  · rintro ⟨_, hK⟩
    refine ⟨hx, fun i a => ?_⟩
    have hxi := hx i
    obtain ⟨k1, k2⟩ := hK i
    rw [hux i]
    cases a
    · simp only [Bool.false_eq_true, if_false]
      rcases eq_or_lt_of_le hxi.1 with h | h
      · rw [← h]; simp
      · have := k1 h; nlinarith
    · simp only [if_true]
      rcases eq_or_lt_of_le hxi.2 with h | h
      · rw [h]; simp
      · have := k2 h; nlinarith
