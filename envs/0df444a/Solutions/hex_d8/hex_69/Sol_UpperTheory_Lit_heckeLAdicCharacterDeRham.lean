-- Prove2me | solution 1 for UpperTheory.Lit.heckeLAdicCharacterDeRham
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T19:00:05.312983+00:00
-- url     : https://prove2.me/submissions/4cc36c07-7e6f-4c7b-8aca-508fff0cc0ce

import Definitions.hex_65.hex_6d.Def_Development_WeilBound_CoreStatements_PublishedTheorems_HeckeLAdicCharacters_Outright
import Definitions.hex_4b.hex_38.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GaloisRepresentations_HeckeDeRham
import Theorems.hex_bd.hex_84.Thm_HodgeLocalDeRhamField_HLdR_field_outright


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Lit
theorem _root_.solution : GlobalTheory.Published.HeckeLAdicCharacterDeRham := HodgeLocalDeRhamField.HLdR.field_outright
end UpperTheory.Lit
