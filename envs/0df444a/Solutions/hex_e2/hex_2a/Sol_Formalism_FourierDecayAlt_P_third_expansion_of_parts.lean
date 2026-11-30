-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.third_expansion_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:55:09.907108+00:00
-- url     : https://prove2.me/submissions/467c7596-519c-4b7a-9ef0-259128db80ff

import Definitions.hex_7b.hex_0c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsotropicNormalFormFullStatement
import Definitions.hex_93.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeadingTermVectorIdentity
import Theorems.hex_6a.hex_1c.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_third_expansion_of_parts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.C3.ExpansionThirdCaseFromComponents :=
  Formalism.FourierDecayAlt.P.SignAntidiagonal.third_expansion_of_parts
end Formalism.FourierDecayAlt.P
