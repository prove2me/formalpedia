-- Prove2me | Theorems.hex_0f.hex_59.Thm_GlobalTheory_T_abelian_hodge_de_rham_of_crystalline_lift
-- name    : GlobalTheory.T.abelian_hodge_de_rham_of_crystalline_lift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:30:28.532903+00:00
-- url     : https://prove2.me/theorems/0f59be1b-a912-56d7-903f-05351a6d15c2
-- title:
--   T: abelian hodge de rham of crystalline lift
-- statement:
--   The T construction uses the abelian hodge de rham of crystalline lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianHodgeDeRhamOfCrystallineLiftStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianHodgeDeRhamOfCrystallineLiftStatement.lean#L7-L8

import Mathlib
import Definitions.hex_8a.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianHodgeDeRhamOfCrystallineLift
import Definitions.hex_1b.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianDeRhamStructure_8e7d272b1de77790
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_77.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianHodgeDeRhamOfCrystallineLiftStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.abelian_hodge_de_rham_of_crystalline_lift : GlobalTheory.Published.CrystallineSmoothLift → GlobalTheory.Published.AbelianHodgeDeRham → GlobalTheory.Published.AbelianDeRham.Hodge := by sorry
