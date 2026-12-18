-- Prove2me | Theorems.hex_26.hex_fb.Thm_GlobalTheory_T_split_existence
-- name    : GlobalTheory.T.split_existence
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T01:46:59.050513+00:00
-- url     : https://prove2.me/theorems/26fb5f3d-f4cc-5288-816a-3c39d99cf030
-- title:
--   T: split existence
-- statement:
--   The T construction uses the split existence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitExistenceStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitExistenceStatement.lean#L6-L7

import Mathlib
import Definitions.hex_ae.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitExistence
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_6d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitExistenceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.split_existence : GlobalTheory.ThK.KP → GlobalTheory.ThK.SplitEx := by sorry
