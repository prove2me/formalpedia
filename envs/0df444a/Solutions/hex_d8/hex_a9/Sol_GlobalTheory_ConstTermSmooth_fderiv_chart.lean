-- Prove2me | solution 1 for GlobalTheory.ConstTermSmooth.fderiv_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:07:12.738161+00:00
-- url     : https://prove2.me/submissions/6cb61fe1-2497-4212-b840-85b00e6506f5

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_5d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermAutomorphicFormIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.ConstTermSmooth
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.ConstTermSmooth
theorem _root_.solution (φ : Sm E a) (g : GA E a) {y : Lie E a} (hy : y ∈ invSet E a) :
    fderiv ℝ (chart φ.1 g) y = ∑ i, chart (lie E a (Module.finBasis ℝ (Lie E a) i) φ).1 g y • coef i y := by
  ext Y
  have e : Y = rmul (lmul (invM y) Y) y := by
    change Matrix.of Y = Matrix.of y * ((Matrix.of y)⁻¹ * Matrix.of Y)
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det _).1 hy)]
  have e2 : ∀ X, rmul X y = lmul y X := fun _ => rfl
  conv_lhs => rw [e, e2, ← (Module.finBasis ℝ (Lie E a)).sum_repr (lmul (invM y) Y)]
  rw [map_sum, map_sum, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, ← e2, ← chart_lieD φ.2 _ g hy, ContinuousLinearMap.smul_apply, smul_eq_mul, mul_comm,
    Complex.real_smul]
  rfl
end GlobalTheory.ConstTermSmooth
