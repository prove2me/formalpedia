-- Prove2me | Theorems.hex_2b.hex_6a.Thm_GlobalTheory_charConstOnTranslates_trivial
-- name    : GlobalTheory.charConstOnTranslates_trivial
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T22:07:20.670803+00:00
-- url     : https://prove2.me/theorems/2b6ab3dd-4bf0-4bef-9ea7-105daff9e73e
-- title:
--   Global Theory: char Const On Translates trivial
-- statement:
--   The Global Theory construction uses the char Const On Translates trivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CharConstOnTranslatesTrivial.lean#L245-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CharConstOnTranslatesTrivial.lean#L245-L279

import Mathlib
import Definitions.hex_51.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousCharUnitsComplexStatement
import Definitions.hex_0a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharConstOnTranslatesTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology

theorem GlobalTheory.charConstOnTranslates_trivial : ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (ψ : (ι → ℂˣ) →* ℂˣ) (θ : ι → ℂ) (T : Set (ι → ℝ)) (C : ℝ) (c : ℂˣ), Continuous ψ →
    (∀ i, (θ i).im ≠ 0) → (∀ y : ι → ℝ, ∃ a ∈ T, ‖a - y‖ ≤ C) →
    (∀ a ∈ T, ∀ z : ι → ℂˣ, (∀ i, (z i : ℂ) = a i + θ i) → ψ z = c) → ψ = 1 := by sorry
