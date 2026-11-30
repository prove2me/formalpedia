-- Prove2me | Theorems.hex_37.hex_28.Thm_GlobalTheory_RootValuationOne_val_root_eq_one
-- name    : GlobalTheory.RootValuationOne.val_root_eq_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:01:04.415284+00:00
-- url     : https://prove2.me/theorems/3728a707-c52a-4cea-8ff2-768406134b5a
-- title:
--   Root Valuation One: val root eq one
-- statement:
--   The Root Valuation One construction uses the val root eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ValRootEqOne.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ValRootEqOne.lean#L19-L25

import Mathlib
import Definitions.hex_01.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValRootEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.RootValuationOne
open Finset

theorem GlobalTheory.RootValuationOne.val_root_eq_one {Ω : Type} [Field Ω] (A : ValuationSubring Ω) {n : ℕ} (hn0 : n ≠ 0)
    {x : Ω} (hx : x ^ n = 1) : A.valuation x = 1 := by sorry
