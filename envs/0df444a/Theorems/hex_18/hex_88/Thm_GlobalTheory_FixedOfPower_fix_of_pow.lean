-- Prove2me | Theorems.hex_18.hex_88.Thm_GlobalTheory_FixedOfPower_fix_of_pow
-- name    : GlobalTheory.FixedOfPower.fix_of_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:31:16.663993+00:00
-- url     : https://prove2.me/theorems/1888b029-4d2d-50ae-adbb-679485446f7e
-- title:
--   Fixed Of Power: fix of pow
-- statement:
--   The Fixed Of Power construction uses the fix of pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RingHomApplyEqPow.lean#L6-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RingHomApplyEqPow.lean#L6-L31

import Mathlib
import Definitions.hex_5c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingHomApplyEqPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FixedOfPower
open Polynomial

theorem GlobalTheory.FixedOfPower.fix_of_pow {k : Type} [Field k] (p : ℕ) [Fact (Nat.Prime p)] [CharP k p]
    (τ : k →+* k) (c : k) (hc : c ^ p = c) : τ c = c := by sorry
