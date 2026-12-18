-- Prove2me | Theorems.hex_2d.hex_fd.Thm_GlobalTheory_T_group_structure_of_published_inputs
-- name    : GlobalTheory.T.group_structure_of_published_inputs
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T04:13:07.977697+00:00
-- url     : https://prove2.me/theorems/2dfd8787-67ec-5d96-ae2e-797b194274c6
-- title:
--   T: group structure of published inputs
-- statement:
--   The T construction uses the group structure of published inputs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GroupStructureOfPublishedInputsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GroupStructureOfPublishedInputsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_54.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupStructureOfHyp
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_3c.hex_04.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HenselianLocalRingOfIsAdicComplete_9ef685ba288a59a1
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_97.hex_5b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CubeTheorem_0981a103bc2b86e9
import Definitions.hex_21.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupStructureOfPublishedInputsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.group_structure_of_published_inputs : GlobalTheory.Published.RaynaudExtension → GlobalTheory.Published.GrothendieckOrthogonality → GlobalTheory.Published.DualAbelianScheme → GlobalTheory.Published.CubeTheorem → GlobalTheory.GroupBplus.GroupSt := by sorry
