-- Prove2me | solution 1 for GlobalTheory.T.etC_b3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T16:23:09.191511+00:00
-- url     : https://prove2.me/submissions/697f0540-582b-4003-8331-f0aedf83d9e5

import Mathlib
import Definitions.hex_49.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistLocalToGlobalStrictlyHenselian
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_0a.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistLocalToGlobalStrictlyHenselianStatement
import Theorems.hex_51.hex_37.Thm_GlobalTheory_EtC_tateTwist_local_to_global_strictlyHenselian


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.EtC.B3 := by
  first | (exact @GlobalTheory.EtC.tateTwist_local_to_global_strictlyHenselian) | (exact GlobalTheory.EtC.tateTwist_local_to_global_strictlyHenselian) | (intros; apply GlobalTheory.EtC.tateTwist_local_to_global_strictlyHenselian  <;> assumption)
end _root_.GlobalTheory.T
