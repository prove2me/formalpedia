-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.analytic_laws_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:57:35.491103+00:00
-- url     : https://prove2.me/submissions/efc22b42-1ebc-4cd4-b382-c6d00755f055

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt MAx1.An
open scoped ComplexConjugate
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.MA.AnLawsOfParts := by
  intro hL hC hCm hU hN r TT hTT
  exact ⟨hL r TT, hC r TT, hCm r TT, (hU r TT hTT).1, (hU r TT hTT).2, hN r TT⟩
end Formalism.FourierDecayAlt.P
