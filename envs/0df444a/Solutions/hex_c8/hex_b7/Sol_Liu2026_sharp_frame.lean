-- Prove2me | solution 1 for Liu2026.sharp_frame
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:31:46.207022+00:00
-- url     : https://prove2.me/submissions/86479e22-94f2-4fcb-bb4b-486f439d7c2d

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
set_option autoImplicit false
set_option autoImplicit false
namespace Liu2026
open Matrix
open scoped ComplexOrder

theorem compF (n : ℕ) (Q : Matrix (Fin n) (Fin 2) ℂ) (a : Fin n) (i j : Fin 2) :
    (Qᴴ * F a * Q) i j = star (Q a i) * Q a j := by
  simp [F, Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply, ite_and]

theorem sum_F (n : ℕ) : ∑ a : Fin n, F a = 1 := by
  ext i j
  simp only [F, Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem F_herm (n : ℕ) (a : Fin n) : (F a).IsHermitian := by
  unfold Matrix.IsHermitian F
  rw [conjTranspose_single, star_one]

theorem diag_no_frame (n : ℕ) (Q : Matrix (Fin n) (Fin 2) ℂ) (hQ : IsFrame Q) :
    ¬ ∀ a : Fin n, ∃ c : ℂ, Qᴴ * F a * Q = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro h
  have hzero : ∀ a, Q a 0 = 0 := by
    intro a
    obtain ⟨c, hc⟩ := h a
    have e00 := congrFun (congrFun hc 0) 0
    have e01 := congrFun (congrFun hc 0) 1
    have e11 := congrFun (congrFun hc 1) 1
    rw [compF] at e00 e01 e11
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at e00 e11
    rw [Matrix.smul_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), smul_zero] at e01
    rcases mul_eq_zero.mp e01 with h0 | h1
    · exact star_eq_zero.mp h0
    · rw [h1, mul_zero] at e11
      rw [← e11] at e00
      rcases mul_eq_zero.mp e00 with h2 | h2
      · exact star_eq_zero.mp h2
      · exact h2
  have h1 := congrFun (congrFun hQ 0) 0
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hzero] at h1

theorem sharp_frame_arch (m : ℕ) :
    ∃ A : Fin m → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ, (∀ j, (A j).IsHermitian) ∧
      ¬ ∃ Q : Matrix (Fin (m + 1)) (Fin 2) ℂ, IsFrame Q ∧ ∀ j, ScalarOn Q (A j) := by
  refine ⟨fun j => F (Fin.castSucc j), fun j => F_herm _ _, ?_⟩
  rintro ⟨Q, hQ, h⟩
  choose c hc using h
  apply diag_no_frame (m + 1) Q hQ
  have hlast : F (Fin.last m) = 1 - ∑ j : Fin m, F (Fin.castSucc j) := by
    rw [← sum_F, Fin.sum_univ_castSucc]; abel
  intro a
  refine Fin.lastCases ?_ (fun j => ⟨c j, hc j⟩) a
  refine ⟨1 - ∑ j, (c j : ℂ), ?_⟩
  rw [hlast, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hQ, Matrix.mul_sum, Matrix.sum_mul]
  simp only [hc, Finset.sum_smul, sub_smul, one_smul]

end Liu2026

open Matrix

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Liu2026 in
theorem solution (m : ℕ) :
    ∃ A : Fin m → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ, (∀ j, (A j).IsHermitian) ∧
      ¬ ∃ Q : Matrix (Fin (m + 1)) (Fin 2) ℂ, IsFrame Q ∧ ∀ j, ScalarOn Q (A j) := by
  apply Liu2026.sharp_frame_arch <;> assumption
