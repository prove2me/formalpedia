-- Prove2me | Theorems.hex_1c.hex_e1.Thm_GlobalTheory_CompHt_Test_countVol_two_pow
-- name    : GlobalTheory.CompHt.Test.countVol_two_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:17:36.474622+00:00
-- url     : https://prove2.me/theorems/1ce19cc4-ebe1-5a15-b2ee-1b54484636c5
-- title:
--   Test: count Vol two pow
-- statement:
--   The Test construction uses the count Vol two pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotIsChowFormIntLineZero.lean#L53-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotIsChowFormIntLineZero.lean#L53-L62

import Mathlib
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_11.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotIsChowFormIntLineZero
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
open GlobalTheory GlobalTheory.CompHt GlobalTheory.CompHt.Test
open MvPolynomial NumberField IsDedekindDomain Module Filter GlobalTheory.ChowHt GlobalTheory.AllWt GlobalTheory.CompHt
open scoped ENNReal

theorem GlobalTheory.CompHt.Test.countVol_two_pow {d a : ℕ} (ha : a ≠ 0) :
    countVol 1 d a (fun τ => ((2 ^ (τ ^ 2) : ℕ) : ℕ∞)) = ENNReal.ofReal (Real.log 2) / d := by sorry
