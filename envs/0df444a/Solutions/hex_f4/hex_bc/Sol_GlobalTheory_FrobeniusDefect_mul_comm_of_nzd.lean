-- Prove2me | solution 1 for GlobalTheory.FrobeniusDefect.mul_comm_of_nzd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:11:10.16788+00:00
-- url     : https://prove2.me/submissions/76919282-aea7-4996-8728-41a865e33893

import Mathlib
import Definitions.hex_c1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusEquationOfTwistedCocycleDefect
import Theorems.hex_c7.hex_ef.Thm_GlobalTheory_FrobeniusDefect_nzd_pow
import Theorems.hex_ed.hex_43.Thm_GlobalTheory_FrobeniusDefect_smul_cancel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FrobeniusDefect
open Matrix
variable {R : Type} [CommRing R] {d : ℕ}
namespace GlobalTheory.FrobeniusDefect
theorem _root_.solution {c : R} (hc : ∀ x : R, c * x = 0 → x = 0)
    {M M' : Matrix (Fin d) (Fin d) R} (h : M * M' = c • 1) : M' * M = c • 1 := by
  have hdet : M.det * M'.det = c ^ d := by
    rw [← Matrix.det_mul, h, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hdM : ∀ x : R, M.det * x = 0 → x = 0 := fun x hx =>
    nzd_pow hc d x (by rw [← hdet, mul_comm M.det, mul_assoc, hx, mul_zero])
  have h0 : M * (M' * M - c • 1) = 0 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, h, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, sub_self]
  have h1 : M.det • (M' * M - c • 1) = M.det • (0 : Matrix (Fin d) (Fin d) R) := by
    calc M.det • (M' * M - c • 1)
          = (M.det • (1 : Matrix (Fin d) (Fin d) R)) * (M' * M - c • 1) := by
            rw [Matrix.smul_mul, Matrix.one_mul]
      _ = M.adjugate * M * (M' * M - c • 1) := by rw [Matrix.adjugate_mul]
      _ = M.det • (0 : Matrix (Fin d) (Fin d) R) := by rw [Matrix.mul_assoc, h0, Matrix.mul_zero, smul_zero]
  exact sub_eq_zero.mp (smul_cancel hdM h1)
end GlobalTheory.FrobeniusDefect
