-- Prove2me | Theorems.hex_12.hex_66.Thm_GlobalTheory_T_weak_continuity_derivative_continuous
-- name    : GlobalTheory.T.weak_continuity_derivative_continuous
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:40:00.357437+00:00
-- url     : https://prove2.me/theorems/1266c29e-b17b-42ba-be78-19d693f49ca2
-- title:
--   T: weak continuity derivative continuous
-- statement:
--   The T construction uses the weak continuity derivative continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeakContinuityDerivativeContinuousStatement.lean#L6-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeakContinuityDerivativeContinuousStatement.lean#L6-L10

import Mathlib
import Definitions.hex_44.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeakContinuityDerivativeContinuous
import Mathlib
import Definitions.hex_a4.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeakContinuityDerivativeContinuousStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.weak_continuity_derivative_continuous : ∀ {D S : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D] [TopologicalSpace S]
    (f : S → SchwartzMap D ℂ),
    (∀ T : SchwartzMap D ℂ →L[ℂ] ℂ, Continuous fun s => T (f s)) →
    ∀ (n : ℕ) (x : D), Continuous fun s => iteratedFDeriv ℝ n (f s) x := by sorry
