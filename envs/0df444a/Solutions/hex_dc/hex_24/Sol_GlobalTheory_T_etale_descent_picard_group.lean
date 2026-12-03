-- Prove2me | solution 1 for GlobalTheory.T.etale_descent_picard_group
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T03:47:08.232151+00:00
-- url     : https://prove2.me/submissions/0d530cfb-4252-465c-b3f7-396e2d120ab7

import Mathlib
import Definitions.hex_2a.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleDescentPicardGroup
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_83.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleDescentPicardGroupStatement
import Theorems.hex_4a.hex_32.Thm_GlobalTheory_EtC_b6pic_holds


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
theorem _root_.solution : GlobalTheory.EtC.DivisorPicardCompatibility := by
  first | (exact @GlobalTheory.EtC.b6pic_holds) | (exact GlobalTheory.EtC.b6pic_holds) | (intros; apply GlobalTheory.EtC.b6pic_holds <;> assumption)
end _root_.GlobalTheory.T
