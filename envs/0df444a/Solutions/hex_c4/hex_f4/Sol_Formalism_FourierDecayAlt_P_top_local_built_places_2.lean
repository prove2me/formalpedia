-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.top_local_built_places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:23:04.799619+00:00
-- url     : https://prove2.me/submissions/f09d0c73-20d8-456b-92f9-9cdff0e23408

import Definitions.hex_fe.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LamSumPos
import Definitions.hex_93.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopLocalBuiltPlaces
import Theorems.hex_6d.hex_91.Thm_Formalism_FourierDecayAlt_P_PBL_topLocB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.P.PBL.TopLocB := Formalism.FourierDecayAlt.P.PBL.topLocB
end Formalism.FourierDecayAlt.P
