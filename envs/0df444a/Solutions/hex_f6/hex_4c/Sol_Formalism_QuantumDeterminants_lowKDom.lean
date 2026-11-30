-- Prove2me | solution 1 for Formalism.QuantumDeterminants.lowKDom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T17:20:38.330508+00:00
-- url     : https://prove2.me/submissions/cad3e07f-9861-4328-ba98-31be0de656cc

import Definitions.hex_36.hex_a3.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_DSLowK
import Definitions.hex_8b.hex_7b.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_DSFdeg
import Definitions.hex_e6.hex_ff.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_DSRatio
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Theorems.hex_af.hex_a5.Thm_Formalism_QuantumDeterminants_low_k_dominant_holds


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
theorem _root_.solution : LowKDom := low_k_dominant_holds
end Formalism.QuantumDeterminants
