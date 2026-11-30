-- Prove2me | Theorems.hex_48.hex_7d.Thm_GlobalTheory_PositionData_count_US
-- name    : GlobalTheory.PositionData.count_US
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:30:48.11127+00:00
-- url     : https://prove2.me/theorems/487df87c-4698-56a0-b26e-4b91b8e889e9
-- title:
--   Position Data: count US
-- statement:
--   The Position Data construction uses the count US property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemIntPts.lean#L40-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemIntPts.lean#L40-L46

import Mathlib
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_39.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemIntPts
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

theorem GlobalTheory.PositionData.count_US (up : Bool) (Fl Fc : Finset ℤ) (b : ℤ) :
    (US up Fl Fc).count (b + wS up Fl Fc) = if b ∈ Fl ∪ Fc then 1 else 0 := by sorry
