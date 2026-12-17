-- Prove2me | Theorems.hex_1e.hex_6d.Thm_GlobalTheory_CxForm_holCount_insert
-- name    : GlobalTheory.CxForm.holCount_insert
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:18:59.505941+00:00
-- url     : https://prove2.me/theorems/1e6d5d28-2b4c-5a74-9727-e45bd33fac4c
-- title:
--   Cx Form: hol Count insert
-- statement:
--   The Cx Form construction uses the hol Count insert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BasSingleMulSelf.lean#L40-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BasSingleMulSelf.lean#L40-L46

import Mathlib
import Definitions.hex_ba.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsTorusActionRot
import Definitions.hex_f7.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BasSingleMulSelf
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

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

theorem GlobalTheory.CxForm.holCount_insert {n : ℕ} {a : Fin (n + n)} {s : Finset (Fin (n + n))} (h : a ∉ s) :
    holCount (insert a s) = holCount s + if a.val < n then 1 else 0 := by sorry
