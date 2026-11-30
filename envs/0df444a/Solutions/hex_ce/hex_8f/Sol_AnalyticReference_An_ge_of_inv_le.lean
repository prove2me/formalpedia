-- Prove2me | solution 1 for AnalyticReference.An.ge_of_inv_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:37:32.198432+00:00
-- url     : https://prove2.me/submissions/c5fb1c25-2c78-4eec-a5fa-885896dc048b

import Mathlib
import Definitions.hex_ae.hex_d9.Def_Development_WeilBound_CoreStatements_CentralCharts_TraceMulReNonneg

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
theorem _root_.solution {Γ : Matrix (Fin r) (Fin r) ℂ} {K : ℝ} (hK : 0 < K) (hΓ : Γ.PosDef)
    (h : ((K : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) - Γ⁻¹).PosSemidef) :
    (Γ - ((K⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)).PosSemidef := by
  have hu : IsUnit Γ.det := IsUnit.mk0 _ hΓ.det_pos.ne'
  have hK' : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  have h1 := hΓ.posSemidef.conjTranspose_mul_mul_same (1 - ((K⁻¹ : ℝ) : ℂ) • Γ⁻¹)
  have h2 := h.smul (a := (((K⁻¹ ^ 2 : ℝ)) : ℂ)) (by exact_mod_cast (by positivity : (0 : ℝ) ≤ K⁻¹ ^ 2))
  convert h1.add h2 using 1
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, hΓ.inv.1.eq]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
    nonsing_inv_mul _ hu, mul_nonsing_inv _ hu, smul_sub, smul_smul, Complex.star_def, Complex.conj_ofReal]
  push_cast
  have e : (K : ℂ)⁻¹ ^ 2 * K = (K : ℂ)⁻¹ := by field_simp
  rw [e, pow_two]
  abel
end AnalyticReference.An
