-- Prove2me | solution 1 for PositivityTheory.RgBcC.CxeAvg.Ak_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:01:15.86863+00:00
-- url     : https://prove2.me/submissions/9b9c1c02-4e18-4941-988d-ee3ad1f6a5d0

import Definitions.hex_47.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_IntegralMulRightHaar
import Definitions.hex_d2.hex_ba.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_HasCompactSupportUK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.CxeAvg
open PositivityTheory.RgTw (Mat)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace PositivityTheory.RgBcC.CxeAvg
theorem _root_.solution (hF : MatrixFrechetDerivativeAtZeroLaws) (lam : Fin n → ℤ) : Ak lam (1 : UK n) = 1 := by
  unfold Ak
  rw [OneMemClass.coe_one, (hF n lam).1]
  exact map_one toEuclideanCLM
end PositivityTheory.RgBcC.CxeAvg
