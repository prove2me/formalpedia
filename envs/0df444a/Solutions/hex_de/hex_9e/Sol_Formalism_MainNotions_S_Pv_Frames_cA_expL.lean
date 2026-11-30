-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.Frames.cA_expL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:45:55.818143+00:00
-- url     : https://prove2.me/submissions/0ebc40c0-a909-43d9-adb1-385a494af97e

import Definitions.hex_5f.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_BigCellConjI
import Definitions.hex_ee.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SpanMemOfImage
import Definitions.hex_fc.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesMeas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.Frames
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.FrameBoundFromBesselTorus
variable {k r : ℕ}
namespace Formalism.MainNotions.S.Pv.Frames
theorem _root_.solution (x : lieE (Nset k r)) : cA k r (expL (Nset k r) x) = expL (Nset k r) (uL k r x) := by
  funext i j
  show (tTi k r * Matrix.of (expL (Nset k r) x) * tT k r) i j =
    NormedSpace.exp (unrealify ((uL k r x : lieE (Nset k r)) : EuclideanSpace ℝ (IxE k r))) i j
  have h1 : Matrix.of (expL (Nset k r) x) = NormedSpace.exp (unrealify (x : EuclideanSpace ℝ (IxE k r))) := rfl
  have h2 : ((uL k r x : lieE (Nset k r)) : EuclideanSpace ℝ (IxE k r)) = uE k r x := rfl
  rw [h1, h2, unrealify_uE, exp_conjI]
end Formalism.MainNotions.S.Pv.Frames
