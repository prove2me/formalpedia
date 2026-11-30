-- Prove2me | solution 1 for GlobalTheory.T.unitLemma_unitary_group_odd_residue_of_lie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:32:40.993326+00:00
-- url     : https://prove2.me/submissions/77fc54b1-40a4-41f2-8523-9ca48ddd447c

import Mathlib
import Definitions.hex_4d.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitLemmaUnitaryGroupOddResidueOfLie
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_6c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitLemmaUnitaryGroupOddResidueOfLieStatement
import Theorems.hex_7a.hex_98.Thm_GlobalTheory_UnitLemma_Orbit_unitLemmaGroup_of_lie


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.UnitLemma Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : UnitLemmaLie → UnitLemmaGroup := by
  first | exact @GlobalTheory.UnitLemma.Orbit.unitLemmaGroup_of_lie | exact GlobalTheory.UnitLemma.Orbit.unitLemmaGroup_of_lie | (intros; apply GlobalTheory.UnitLemma.Orbit.unitLemmaGroup_of_lie <;> assumption)
end _root_.GlobalTheory.T
