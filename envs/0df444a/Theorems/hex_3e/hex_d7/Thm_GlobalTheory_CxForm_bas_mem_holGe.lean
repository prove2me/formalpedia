-- Prove2me | Theorems.hex_3e.hex_d7.Thm_GlobalTheory_CxForm_bas_mem_holGe
-- name    : GlobalTheory.CxForm.bas_mem_holGe
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:29:56.251082+00:00
-- url     : https://prove2.me/theorems/3ed70b0a-de61-5930-8969-95ac9f320b5e
-- title:
--   Cx Form: bas mem hol Ge
-- statement:
--   The Cx Form construction uses the bas mem hol Ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BasSingleMulSelf.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BasSingleMulSelf.lean#L31-L32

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

theorem GlobalTheory.CxForm.bas_mem_holGe {n : ℕ} (S : Finset (Fin (n + n))) : bas n S ∈ holGe n (holCount S) := by sorry
