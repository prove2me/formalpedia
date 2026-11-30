-- Prove2me | Theorems.hex_10.hex_22.Thm_GlobalTheory_RootValuationOne_sub_pow_lt_one
-- name    : GlobalTheory.RootValuationOne.sub_pow_lt_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:00:48.869739+00:00
-- url     : https://prove2.me/theorems/10221714-4ca6-50b3-9879-c8e3b3060612
-- title:
--   Root Valuation One: sub pow lt one
-- statement:
--   The Root Valuation One construction uses the sub pow lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ValRootEqOne.lean#L7-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ValRootEqOne.lean#L7-L17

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

theorem GlobalTheory.RootValuationOne.sub_pow_lt_one {Ω : Type} [Field Ω] (A : ValuationSubring Ω) {x y : Ω}
    (hx : A.valuation x ≤ 1) (hy : A.valuation y ≤ 1) (hd : A.valuation (x - y) < 1) (i : ℕ) :
    A.valuation (x ^ i - y ^ i) < 1 := by sorry
