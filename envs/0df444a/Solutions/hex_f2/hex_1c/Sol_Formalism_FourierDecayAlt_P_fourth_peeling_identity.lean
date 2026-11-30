-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.fourth_peeling_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:02:13.326197+00:00
-- url     : https://prove2.me/submissions/ec537521-b723-426a-a3e4-1262eab9df9a

import Definitions.hex_7b.hex_0c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsotropicNormalFormFullStatement
import Definitions.hex_93.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeadingTermVectorIdentity
import Theorems.hex_b6.hex_67.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_fourth_peeling_identity


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.C3.PeelingDualCovector :=
  Formalism.FourierDecayAlt.P.SignAntidiagonal.fourth_peeling_identity
end Formalism.FourierDecayAlt.P
