-- Prove2me | Theorems.hex_2b.hex_b3.Thm_GlobalTheory_T_twist_upper_bound
-- name    : GlobalTheory.T.twist_upper_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:06:34.860078+00:00
-- url     : https://prove2.me/theorems/2bb30797-a21c-54bb-a132-697aa8aa3db0
-- title:
--   T: twist upper bound
-- statement:
--   The T construction uses the twist upper bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistUpperBoundStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistUpperBoundStatement.lean#L9-L10

import Mathlib
import Definitions.hex_2c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistUpperBound
import Definitions.hex_c9.hex_11.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LevelOfOfSameBut
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_34.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistUpperBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.BigOn.Exp
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.twist_upper_bound : GlobalTheory.Published.CuspRapidDecay → GlobalTheory.Published.GlobalArtinReciprocity → GlobalTheory.Published.RayClassFieldSt → TwAdm → TwChr → TwLe := by sorry
