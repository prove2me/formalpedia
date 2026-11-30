-- Prove2me | solution 1 for GlobalTheory.abs_log_norm_det_sign_add_sub_re_trace_le_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:58:18.951608+00:00
-- url     : https://prove2.me/submissions/d58a028a-6a6e-49dc-8116-b06b4e4d879d

import Mathlib
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
import Theorems.hex_03.hex_b1.Thm_GlobalTheory_l2_opNorm_diagonal_sign_le
import Theorems.hex_6e.hex_02.Thm_GlobalTheory_abs_log_norm_det_one_add_sub_re_trace_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
open GlobalTheory
variable {n : Type*} [Fintype n] [DecidableEq n]
namespace GlobalTheory
theorem _root_.solution {j : n → ℂ}
    (hj : ∀ k, j k = 1 ∨ j k = -1) {E : Matrix n n ℂ} {t : ℝ} (hE : ‖E‖ ≤ t) (ht : t < 1) :
    (diagonal j + E).det ≠ 0 ∧
      |Real.log ‖(diagonal j + E).det‖ - (diagonal j * E).trace.re| ≤
        Fintype.card n * t ^ 2 / (2 * (1 - t)) := by
  have hJ : diagonal j * diagonal j = (1 : Matrix n n ℂ) := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    ext k
    rcases hj k with h | h <;> simp [h]
  have h1 : diagonal j + E = diagonal j * (1 + diagonal j * E) := by
    rw [mul_add, mul_one, ← mul_assoc, hJ, one_mul]
  have h2 : ‖(diagonal j).det‖ = 1 := by
    rw [det_diagonal, norm_prod]
    refine Finset.prod_eq_one fun k _ => ?_
    rcases hj k with h | h <;> simp [h]
  have h3 : ‖diagonal j * E‖ ≤ t := by
    have := l2_opNorm_mul (diagonal j) E
    have := l2_opNorm_diagonal_sign_le hj
    nlinarith [norm_nonneg E]
  obtain ⟨h4, h5⟩ := abs_log_norm_det_one_add_sub_re_trace_le h3 ht
  rw [h1, det_mul, norm_mul, h2, one_mul]
  exact ⟨mul_ne_zero (norm_ne_zero_iff.1 (by rw [h2]; exact one_ne_zero)) h4, h5⟩
end GlobalTheory
