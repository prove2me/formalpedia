-- Prove2me | solution 1 for AnalyticReference.An.logdet_dual_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:44:18.213802+00:00
-- url     : https://prove2.me/submissions/ca4c50ce-42a7-418a-a7d2-1b8b47c41611

import Mathlib
import Definitions.hex_ae.hex_d9.Def_Development_WeilBound_CoreStatements_CentralCharts_TraceMulReNonneg
import Theorems.hex_a1.hex_d5.Thm_AnalyticReference_An_det_re_pos
import Theorems.hex_9f.hex_5b.Thm_AnalyticReference_An_det_eq_re
import Theorems.hex_b8.hex_dc.Thm_AnalyticReference_An_logdet_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An
open Matrix
open scoped ComplexOrder MatrixOrder
variable {r k : ℕ}
namespace AnalyticReference.An
theorem _root_.solution {Y : Matrix (Fin k) (Fin k) ℂ} (hY : Y.PosDef) (B C : Matrix (Fin k) (Fin r) ℂ)
    (hM : (Cᴴ * Y * C).PosDef) (hG : (Bᴴ * Y⁻¹ * B).PosDef) (hN : (Cᴴ * B).det ≠ 0) :
    2 * Real.log ‖(Cᴴ * B).det‖ - Real.log (Cᴴ * Y * C).det.re ≤ Real.log (Bᴴ * Y⁻¹ * B).det.re := by
  set M := Cᴴ * Y * C with hMd
  set N := Cᴴ * B with hNd
  have huY : IsUnit Y.det := IsUnit.mk0 _ hY.det_pos.ne'
  have huM : IsUnit M.det := IsUnit.mk0 _ hM.det_pos.ne'
  have hP : (Nᴴ * M⁻¹ * N).PosDef := hM.inv.conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 (IsUnit.mk0 _ hN)))
  have h1 := hY.inv.posSemidef.conjTranspose_mul_mul_same (B - Y * C * M⁻¹ * N)
  have e : (B - Y * C * M⁻¹ * N)ᴴ * Y⁻¹ * (B - Y * C * M⁻¹ * N) = Bᴴ * Y⁻¹ * B - Nᴴ * M⁻¹ * N := by
    have a1 : (Y * C * M⁻¹ * N)ᴴ * Y⁻¹ = Nᴴ * M⁻¹ * Cᴴ := by
      simp only [conjTranspose_mul, hM.inv.1.eq, hY.1.eq, Matrix.mul_assoc, mul_nonsing_inv _ huY, Matrix.mul_one]
    have a2 : Bᴴ * Y⁻¹ * (Y * C * M⁻¹ * N) = Nᴴ * M⁻¹ * N := by
      rw [hNd, conjTranspose_mul, conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ huY]
    have a3 : Nᴴ * M⁻¹ * Cᴴ * (Y * C * M⁻¹ * N) = Nᴴ * M⁻¹ * N := by
      have : Nᴴ * M⁻¹ * Cᴴ * (Y * C * M⁻¹ * N) = Nᴴ * M⁻¹ * (M * M⁻¹) * N := by
        rw [hMd]; simp only [Matrix.mul_assoc]
      rw [this, mul_nonsing_inv _ huM, Matrix.mul_one]
    have a4 : Nᴴ * M⁻¹ * Cᴴ * B = Nᴴ * M⁻¹ * N := by rw [Matrix.mul_assoc _ Cᴴ]
    rw [conjTranspose_sub, Matrix.sub_mul, a1, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, a2, a3, a4]
    abel
  rw [e] at h1
  have h2 := logdet_mono hP hG h1
  have h3 : (Nᴴ * M⁻¹ * N).det = ((‖N.det‖ ^ 2 * (M.det.re)⁻¹ : ℝ) : ℂ) := by
    rw [det_mul, det_mul, det_conjTranspose, det_nonsing_inv, Ring.inverse_eq_inv, det_eq_re hM]
    push_cast
    rw [← Complex.conj_mul', Complex.star_def, Complex.ofReal_re]; ring
  rw [h3, Complex.ofReal_re, Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.2 hN)) (inv_ne_zero (det_re_pos hM).ne'),
    Real.log_pow, Real.log_inv] at h2
  push_cast at h2
  linarith
end AnalyticReference.An
