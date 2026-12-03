-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.model_frame_analytic_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:57:41.113498+00:00
-- url     : https://prove2.me/submissions/92035e3e-6839-4035-a20e-857a23a52fd0

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA MAx1
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.MA.ModelFrameAnOfParts := by
  intro hF hA P hP l hl hlk
  have hT : 0 ≤ P.TT := by unfold M.Par.TT; exact (mul_pos hP.T_pos hP.T'_pos).le
  exact hF P hP l hl hlk (DQ P) (hA P.r P.TT hT)
end Formalism.FourierDecayAlt.P
