-- Prove2me | Theorems.hex_0b.hex_e1.Thm_GlobalTheory_HodgeMultNum_five_le_of_pow
-- name    : GlobalTheory.HodgeMultNum.five_le_of_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T14:24:30.86488+00:00
-- url     : https://prove2.me/theorems/0be14d80-2073-5131-9683-98d66b399e8f
-- title:
--   Hodge Mult Num: five le of pow
-- statement:
--   The Hodge Mult Num construction uses the five le of pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeLineMultipleLeFamilyThreshold.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeLineMultipleLeFamilyThreshold.lean#L32-L37

import Mathlib
import Definitions.hex_f0.hex_a9.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SingleIndexPlacesAreTwisted
import Definitions.hex_e7.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BadShareSizeBoundsAlongFamilyStatement
import Definitions.hex_32.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeLineMultipleLeFamilyThreshold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HodgeMultNum

theorem GlobalTheory.HodgeMultNum.five_le_of_pow (r f : ℕ) (hr : 100 ≤ r) (h : (r : ℝ) / 2 * (7 / 8 : ℝ) ^ f ≤ 1 / 16) : 5 ≤ f := by sorry
