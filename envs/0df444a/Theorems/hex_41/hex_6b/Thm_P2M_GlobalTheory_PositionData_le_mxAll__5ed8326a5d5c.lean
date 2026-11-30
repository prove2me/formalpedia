-- Prove2me | Theorems.hex_41.hex_6b.Thm_P2M_GlobalTheory_PositionData_le_mxAll__5ed8326a5d5c
-- name    : P2M_GlobalTheory_PositionData_le_mxAll__5ed8326a5d5c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:04:32.91345+00:00
-- url     : https://prove2.me/theorems/416b6c7f-5d9e-5df6-b503-8706690ab226
-- title:
--   P2 M Global Theory Position Data le mx All  5ed8326a5d5c: P2 M Global Theory Position Data le mx All  5ed8326a5d5c
-- statement:
--   The P2 M Global Theory Position Data le mx All  5ed8326a5d5c construction uses the P2 M Global Theory Position Data le mx All  5ed8326a5d5c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JumpPositionConditionsAtLetter.lean#L35-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JumpPositionConditionsAtLetter.lean#L35-L36

import Mathlib
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_39.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemIntPts
import Definitions.hex_7f.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JumpPositionConditionsAtLetter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open GlobalTheory GlobalTheory.PositionData

theorem P2M_GlobalTheory_PositionData_le_mxAll__5ed8326a5d5c (t : ℕ) (Fl Fc : Finset ℤ) : (t : ℤ) - 1 ≤ mxAll t Fl Fc := by sorry

alias «GlobalTheory».«PositionData».«le_mxAll'» := P2M_GlobalTheory_PositionData_le_mxAll__5ed8326a5d5c
