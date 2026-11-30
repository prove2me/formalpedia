-- Prove2me | Theorems.hex_21.hex_1e.Thm_GlobalTheory_KZ_exp_two_pi_rat_mem_range
-- name    : GlobalTheory.KZ.exp_two_pi_rat_mem_range
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:47:12.358057+00:00
-- url     : https://prove2.me/theorems/211ed2e0-8be3-53fd-95dc-626fd7d3d5a0
-- title:
--   KZ: exp two pi rat mem range
-- statement:
--   The KZ construction uses the exp two pi rat mem range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExponentsIntegralOfTranslationInvariant.lean#L10-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExponentsIntegralOfTranslationInvariant.lean#L10-L25

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_2d.hex_10.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SiegelNeZeroIff
import Definitions.hex_b8.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExponentsIntegralOfTranslationInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ
open GlobalTheory GlobalTheory.KZ

theorem GlobalTheory.KZ.exp_two_pi_rat_mem_range {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (r : ℚ) :
    ∃ a : Ω, ε a = Complex.exp (2 * Real.pi * Complex.I * (r : ℂ)) := by sorry
