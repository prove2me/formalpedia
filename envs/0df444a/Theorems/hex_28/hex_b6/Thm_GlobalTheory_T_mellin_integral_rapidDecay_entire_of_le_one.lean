-- Prove2me | Theorems.hex_28.hex_b6.Thm_GlobalTheory_T_mellin_integral_rapidDecay_entire_of_le_one
-- name    : GlobalTheory.T.mellin_integral_rapidDecay_entire_of_le_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:14:07.568119+00:00
-- url     : https://prove2.me/theorems/28b60323-97db-5d27-8694-7b605dbf8d72
-- title:
--   T: mellin integral rapid Decay entire of le one
-- statement:
--   The T construction uses the mellin integral rapid Decay entire of le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MellinIntegralRapidDecayEntireOfLeOneStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MellinIntegralRapidDecayEntireOfLeOneStatement.lean#L8-L9

import Mathlib
import Definitions.hex_39.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MellinIntegralRapidDecayEntireOfLeOne
import Mathlib
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
import Definitions.hex_ae.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MellinIntegralRapidDecayEntireOfLeOneStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mellin_integral_rapidDecay_entire_of_le_one : ∀ (X : Type) [MeasurableSpace X] (ν : Measure X) (δ : X → ℝ) (F : X → ℂ), Measurable δ → (∀ᵐ x ∂ν, 0 < δ x ∧ δ x ≤ 1) → Integrable δ ν → AEStronglyMeasurable F ν → (∀ K : ℕ, ∃ C : ℝ, ∀ᵐ x ∂ν, ‖F x‖ ≤ C * δ x ^ K) → (∀ s : ℂ, Integrable (fun x => F x * (δ x : ℂ) ^ s) ν) ∧ Differentiable ℂ fun s : ℂ => ∫ x, F x * (δ x : ℂ) ^ s ∂ν := by sorry
