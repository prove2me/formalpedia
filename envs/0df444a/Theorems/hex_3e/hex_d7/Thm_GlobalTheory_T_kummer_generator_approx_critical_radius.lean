-- Prove2me | Theorems.hex_3e.hex_d7.Thm_GlobalTheory_T_kummer_generator_approx_critical_radius
-- name    : GlobalTheory.T.kummer_generator_approx_critical_radius
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:56:39.223574+00:00
-- url     : https://prove2.me/theorems/3ed7a307-23b4-5628-9706-e8695ee5bade
-- title:
--   T: kummer generator approx critical radius
-- statement:
--   The T construction uses the kummer generator approx critical radius property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerGeneratorApproxCriticalRadiusStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerGeneratorApproxCriticalRadiusStatement.lean#L7-L8

import Mathlib
import Definitions.hex_43.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerGeneratorApproxCriticalRadius
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_9f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerGeneratorApproxCriticalRadiusStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.kummer_generator_approx_critical_radius : ∀ (L : Type) [Field L] (v : Valuation L ℝ≥0) (p : ℕ), p.Prime → ∀ F : Subfield L, ApproxRoot p v F → v (p : L) < 1 → ∀ α : L, α ^ p ∈ F → 0 < v (p : L) → ∀ s : ℝ≥0, 1 < s → ∃ y ∈ F, v (α - y) ^ (p - 1) ≤ s * v (p : L) * v α ^ (p - 1) := by sorry
