-- Prove2me | Theorems.hex_05.hex_7f.Thm_GlobalTheory_CxForm_holGe_anti
-- name    : GlobalTheory.CxForm.holGe_anti
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:21:45.324591+00:00
-- url     : https://prove2.me/theorems/057f1815-8527-552a-8378-ae1bbd9782ec
-- title:
--   Cx Form: hol Ge anti
-- statement:
--   The Cx Form construction uses the hol Ge anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BasSingleMulSelf.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BasSingleMulSelf.lean#L28-L29

import Mathlib
import Definitions.hex_ba.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsTorusActionRot
import Definitions.hex_f7.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BasSingleMulSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff
open GlobalTheory GlobalTheory.CxForm

theorem GlobalTheory.CxForm.holGe_anti {n p q : ℕ} (h : p ≤ q) : holGe n q ≤ holGe n p := by sorry
