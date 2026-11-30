-- Prove2me | Theorems.hex_1f.hex_3e.Thm_UpperTheory_exists_linearly_disjoint_span
-- name    : UpperTheory.exists_linearly_disjoint_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:31:38.834841+00:00
-- url     : https://prove2.me/theorems/1f3ec04b-ac06-4991-996f-df6fb2c64391
-- title:
--   Upper Theory: exists linearly disjoint span
-- statement:
--   The Upper Theory construction uses the exists linearly disjoint span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsLinearlyDisjointSpan.lean#L3-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsLinearlyDisjointSpan.lean#L3-L36

import Mathlib
import Definitions.hex_61.hex_0f.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsLinearlyDisjointSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.exists_linearly_disjoint_span :
    ∀ (K W V : Type) [Field K] [AddCommGroup W] [Module K W] [AddCommGroup V] [Module ℂ V] (σ : K →+* ℂ) (rd : W →ₛₗ[σ] V) (C : Submodule K W) (Q : V), Q ∈ Submodule.span ℂ (rd '' (C : Set W)) → ∃ (m : ℕ) (ε : Fin m → ℂ) (g : Fin m → W), (∀ a : Fin m → K, ∑ j, σ (a j) * ε j = 0 → a = 0) ∧ (∀ j, g j ∈ C) ∧ Q = ∑ j, ε j • rd (g j) := by sorry
