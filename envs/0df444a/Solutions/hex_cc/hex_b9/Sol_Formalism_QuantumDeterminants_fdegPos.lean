-- Prove2me | solution 1 for Formalism.QuantumDeterminants.fdegPos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T11:34:08.298577+00:00
-- url     : https://prove2.me/submissions/413aba6f-097e-417c-b867-2a5758e0fda4

import Definitions.hex_36.hex_a3.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_DSLowK
import Definitions.hex_8b.hex_7b.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_DSFdeg
import Definitions.hex_e6.hex_ff.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_DSRatio
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Theorems.hex_8e.hex_f0.Thm_Formalism_QuantumDeterminants_formal_degree_pos_holds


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
theorem _root_.solution : FdegPos := formal_degree_pos_holds
end Formalism.QuantumDeterminants
