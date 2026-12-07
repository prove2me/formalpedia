-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.head_letter_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:22:02.766098+00:00
-- url     : https://prove2.me/submissions/914aa51c-c43b-422d-b87b-58e4c78733a8

import Definitions.hex_bb.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadLetterOfMinusPos
import Definitions.hex_68.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLMinusPosOfParts
import Definitions.hex_be.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLFinal
import Theorems.hex_91.hex_01.Thm_Formalism_FourierDecayAlt_P_CutHL_head_letter_of_minus_positive

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.P.LevelPointCoordinates.HeadLetter := Formalism.FourierDecayAlt.P.CutHL.head_letter_of_minus_positive
end Formalism.FourierDecayAlt.P
