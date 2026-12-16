-- Prove2me | solution 1 for Liu2026.diag_no_frame
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:32:23.997708+00:00
-- url     : https://prove2.me/submissions/ee3494a8-80b1-40be-8cb3-22c6dafa35d1

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
set_option autoImplicit false
set_option autoImplicit false
namespace Liu2026
open Matrix
open scoped ComplexOrder

theorem compF (n : ℕ) (Q : Matrix (Fin n) (Fin 2) ℂ) (a : Fin n) (i j : Fin 2) :
    (Qᴴ * F a * Q) i j = star (Q a i) * Q a j := by
  simp [F, Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply, ite_and]

theorem diag_no_frame_arch (n : ℕ) (Q : Matrix (Fin n) (Fin 2) ℂ) (hQ : IsFrame Q) :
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

end Liu2026

open Matrix

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Liu2026 in
theorem solution (n : ℕ) (Q : Matrix (Fin n) (Fin 2) ℂ) (hQ : IsFrame Q) :
    ¬ ∀ a : Fin n, ∃ c : ℂ, Qᴴ * F a * Q = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  apply Liu2026.diag_no_frame_arch <;> assumption
