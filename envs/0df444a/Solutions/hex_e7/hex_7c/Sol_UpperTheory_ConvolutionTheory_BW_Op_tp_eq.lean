-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.BW.Op.tp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T00:46:01.993469+00:00
-- url     : https://prove2.me/submissions/a457e36c-cc92-4dcb-8148-fe43a577a2c5

import Definitions.hex_82.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TensFun
import Definitions.hex_50.hex_4b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_KillOp
import Theorems.hex_3f.hex_82.Thm_UpperTheory_ConvolutionTheory_BW_Op_tp_monomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField MvPolynomial Filter Topology UpperTheory.ConvolutionTheory PositivityTheory.Rg.Fx
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.BW UpperTheory.ConvolutionTheory.BW.Op
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
  (ev : PR K n →+* (H →L[ℂ] H)) (B : H →L[ℂ] H)
namespace UpperTheory.ConvolutionTheory.BW.Op
theorem _root_.solution (p : MvPolynomial (Ix K n) ℂ) :
    tp ev B p = ∑ α ∈ p.support, p.coeff α • (B ^ α.degree * zm ev α) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← tp_monomial, ← map_smul, smul_monomial, smul_eq_mul, mul_one]
end UpperTheory.ConvolutionTheory.BW.Op
