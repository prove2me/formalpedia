-- Prove2me | solution 1 for GlobalTheory.T.crystallineDeRham_abelianStructure_of_statements
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:35:23.586303+00:00
-- url     : https://prove2.me/submissions/89e65f62-8935-47aa-bd36-38e109fcd98a

import Mathlib
import Definitions.hex_cf.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineDeRhamAbelianStructureOfStatements
import Definitions.hex_1b.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianDeRhamStructure_8e7d272b1de77790
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_af.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineDeRhamAbelianStructureOfStatementsStatement
import Theorems.hex_fb.hex_42.Thm_GlobalTheory_Published_abelianDeRhamStructure_crystallineDeRham_of_hypotheses


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.CrystallineSmoothLift → GlobalTheory.Published.AbelianHodgeDeRham → GlobalTheory.Published.AbelianDeRhamStructure ∧ GlobalTheory.Published.CrystallineDeRham := by
  first | exact @GlobalTheory.Published.abelianDeRhamStructure_crystallineDeRham_of_hypotheses | exact GlobalTheory.Published.abelianDeRhamStructure_crystallineDeRham_of_hypotheses | (intros; apply GlobalTheory.Published.abelianDeRhamStructure_crystallineDeRham_of_hypotheses <;> assumption)
end _root_.GlobalTheory.T
