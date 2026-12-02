-- Prove2me | solution 1 for UnitaryProducts.Corrector.norm_positiveFrameSeries_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:09:08.129548+00:00
-- url     : https://prove2.me/submissions/21ab9c29-876a-4ef9-82f7-de88a28f72a1

module
public import Definitions.hex_52.hex_56.Def_UnitaryProducts_Corrector_IntegratedComparison
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Theorems.hex_82.hex_cf.Thm_UnitaryProducts_Corrector_summable_frameBound_majorant
public import Theorems.hex_a2.hex_d8.Thm_UnitaryProducts_Corrector_summable_norm_positiveFrameSeries
public import Theorems.hex_93.hex_fa.Thm_UnitaryProducts_Corrector_frameCoeff_nonneg


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator
open Real
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]
omit [CompleteSpace A]
namespace UnitaryProducts.Corrector
theorem _root_.solution {a : A} {w : ℝ} (ha : ‖a‖ ≤ w) (hw : w < 2 * π) :
    ‖positiveFrameSeries a‖ ≤ frameBound w := by
  have hs := summable_norm_positiveFrameSeries a (ha.trans_lt hw)
  apply (norm_tsum_le_tsum_norm hs).trans
  apply hs.tsum_le_tsum (fun n ↦ ?_)
    (summable_frameBound_majorant ((norm_nonneg a).trans ha) hw)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (frameCoeff_nonneg n)]
  exact mul_le_mul_of_nonneg_left ((norm_pow_le a n).trans
    (pow_le_pow_left₀ (norm_nonneg a) ha n)) (frameCoeff_nonneg n)
end UnitaryProducts.Corrector
