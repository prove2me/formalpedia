-- Prove2me | Theorems.hex_21.hex_82.Thm_GlobalTheory_integral_mul_cpow_of_rapid_decay_entire
-- name    : GlobalTheory.integral_mul_cpow_of_rapid_decay_entire
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T02:53:09.610252+00:00
-- url     : https://prove2.me/theorems/21822f32-64e6-5bf1-8866-395c707f0ebf
-- title:
--   Global Theory: integral mul cpow of rapid decay entire
-- statement:
--   The Global Theory construction uses the integral mul cpow of rapid decay entire property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MellinIntegralRapidDecayEntireOfLeOne.lean#L8-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MellinIntegralRapidDecayEntireOfLeOne.lean#L8-L85

import Mathlib
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
import Definitions.hex_39.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MellinIntegralRapidDecayEntireOfLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.ThetaPoisson GroundTheory.Global GroundTheory.Global.IdeleGroup
open scoped ComplexConjugate nonZeroDivisors ContDiff
open GlobalTheory

theorem GlobalTheory.integral_mul_cpow_of_rapid_decay_entire :
    ∀ (X : Type) [MeasurableSpace X] (ν : Measure X) (δ : X → ℝ) (F : X → ℂ), Measurable δ →
      (∀ᵐ x ∂ν, 0 < δ x ∧ δ x ≤ 1) → Integrable δ ν → AEStronglyMeasurable F ν →
      (∀ K : ℕ, ∃ C : ℝ, ∀ᵐ x ∂ν, ‖F x‖ ≤ C * δ x ^ K) →
      (∀ s : ℂ, Integrable (fun x => F x * (δ x : ℂ) ^ s) ν) ∧
        Differentiable ℂ fun s : ℂ => ∫ x, F x * (δ x : ℂ) ^ s ∂ν := by sorry
