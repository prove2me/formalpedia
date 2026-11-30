-- Prove2me | solution 1 for Formalism.QuantumDeterminants.capelli_highest_weight_conjugated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T19:37:39.822838+00:00
-- url     : https://prove2.me/submissions/3f365047-79de-420e-9f47-b1d64108577a

import Definitions.hex_17.hex_d7.Def_Formalism_FormalDegreeBessel_StatementIO
import Definitions.hex_9a.hex_e4.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_IOCentral
import Definitions.hex_d2.hex_e5.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_IOLeft
import Definitions.hex_52.hex_b1.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_CapelliHighestWeightConjugated
import Theorems.hex_e4.hex_46.Thm_Formalism_QuantumDeterminants_capHWH_of
import Theorems.hex_2f.hex_e1.Thm_Formalism_QuantumDeterminants_gl_relation_adjoint_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ContDiff
noncomputable section
open Formalism Formalism.QuantumDeterminants
open Formalism.REAL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.QuantumDeterminants
theorem _root_.solution : CapHWH := capHWH_of gl_relation_adjoint_holds
end Formalism.QuantumDeterminants
