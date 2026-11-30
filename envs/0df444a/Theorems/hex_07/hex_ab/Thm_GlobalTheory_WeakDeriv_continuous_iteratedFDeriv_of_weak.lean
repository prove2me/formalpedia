-- Prove2me | Theorems.hex_07.hex_ab.Thm_GlobalTheory_WeakDeriv_continuous_iteratedFDeriv_of_weak
-- name    : GlobalTheory.WeakDeriv.continuous_iteratedFDeriv_of_weak
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:13:25.06829+00:00
-- url     : https://prove2.me/theorems/07abd12f-dec3-488d-928e-9552fe96d5d4
-- title:
--   Weak Deriv: continuous iterated FDeriv of weak
-- statement:
--   The Weak Deriv construction uses the continuous iterated FDeriv of weak property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeakContinuityDerivativeContinuous.lean#L17-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeakContinuityDerivativeContinuous.lean#L17-L32

import Mathlib
import Definitions.hex_61.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousIteratedFDerivApply
import Definitions.hex_44.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeakContinuityDerivativeContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.WeakDeriv

theorem GlobalTheory.WeakDeriv.continuous_iteratedFDeriv_of_weak {D S : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] [TopologicalSpace S]
    (f : S → SchwartzMap D ℂ)
    (hf : ∀ T : SchwartzMap D ℂ →L[ℂ] ℂ, Continuous fun s => T (f s))
    (n : ℕ) (x : D) : Continuous fun s => iteratedFDeriv ℝ n (f s) x := by sorry
