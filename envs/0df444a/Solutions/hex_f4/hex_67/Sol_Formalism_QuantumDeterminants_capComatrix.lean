-- Prove2me | solution 1 for Formalism.QuantumDeterminants.capComatrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T17:12:41.782611+00:00
-- url     : https://prove2.me/submissions/cad1c906-1b7e-4cf6-8cef-c14140dccfa5

import Definitions.hex_d2.hex_e5.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_IOLeft
import Definitions.hex_9a.hex_e4.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_IOCentral
import Definitions.hex_52.hex_b1.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_CapelliHighestWeightConjugated
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Theorems.hex_d4.hex_f2.Thm_Formalism_QuantumDeterminants_capelli_comatrix_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.QuantumDeterminants
namespace Formalism.QuantumDeterminants
theorem _root_.solution : CapComatrix := capelli_comatrix_holds
end Formalism.QuantumDeterminants
