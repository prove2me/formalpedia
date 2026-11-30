-- Prove2me | Theorems.hex_44.hex_24.Thm_GlobalTheory_Kg_isAlgLow_zero
-- name    : GlobalTheory.Kg.isAlgLow_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:05:17.382957+00:00
-- url     : https://prove2.me/theorems/4424a4b1-4d0f-4e88-ba60-8244108a5897
-- title:
--   Kg: is Alg Low zero
-- statement:
--   The Kg construction uses the is Alg Low zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsAlgLowZero.lean#L197-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsAlgLowZero.lean#L197-L209

import Mathlib
import Definitions.hex_b7.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BasicForm
import Definitions.hex_2f.hex_c9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DefsRep
import Definitions.hex_ab.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAlgLowZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ChartRestriction.DS Matrix
open GlobalTheory GlobalTheory.Kg

theorem GlobalTheory.Kg.isAlgLow_zero {T : Type} [Fintype T] [DecidableEq T] (n : ℕ) :
    IsAlgLow (T := T) (n := n) (d := 1) (fun _ _ _ => 0) (fun _ _ => 0) := by sorry
