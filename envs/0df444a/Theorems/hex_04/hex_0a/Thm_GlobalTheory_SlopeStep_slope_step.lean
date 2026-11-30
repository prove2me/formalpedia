-- Prove2me | Theorems.hex_04.hex_0a.Thm_GlobalTheory_SlopeStep_slope_step
-- name    : GlobalTheory.SlopeStep.slope_step
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:06:16.532432+00:00
-- url     : https://prove2.me/theorems/040a6bd9-f1f6-470d-a971-bc707e1913b2
-- title:
--   Slope Step: slope step
-- statement:
--   The Slope Step construction uses the slope step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelLemmaSmallVector.lean#L60-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelLemmaSmallVector.lean#L60-L196

import Mathlib
import Definitions.hex_eb.hex_a5.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ArakelovDegreeEqDegreeOfFamily
import Definitions.hex_56.hex_01.Def_ReciprocityTheory_SemistableReduction_SemiDegCA
import Definitions.hex_a1.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelLemmaSmallVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory
open scoped ComplexOrder
open GlobalTheory GlobalTheory.SlopeStep

theorem GlobalTheory.SlopeStep.slope_step : ∀ (K : Type) [Field K] [NumberField K] (r : ℕ) (hE : HermFam K (Fin r → K)) (E : Submodule (𝓞 K) (Fin r → K)) (V : Submodule K (Fin r → K)) (f : (Fin r → K) →ₗ[K] K) (u : Fin r → K) (B : (K →+* ℂ) → ℝ), E.FG → Submodule.span K (E : Set (Fin r → K)) = ⊤ → u ∈ E → u ∈ V → f u ≠ 0 → (∀ σ, 0 < B σ) → (∀ (σ : K →+* ℂ) (q : ℕ) (v : Fin q → Fin r → K) (c : Fin q → ℂ), (∀ a, v a ∈ V) → ‖∑ a, c a * σ (f (v a))‖ ^ 2 ≤ B σ ^ 2 * (∑ a, ∑ b, starRingEnd ℂ (c a) * c b * hE.form σ (v a) (v b)).re) → deg hE (E ⊓ V.restrictScalars (𝓞 K)) - deg hE (E ⊓ (V ⊓ LinearMap.ker f).restrictScalars (𝓞 K)) ≤ (Real.log ((Submodule.span (𝓞 K) {f u}).toAddSubgroup.relIndex ((E ⊓ V.restrictScalars (𝓞 K)).map (f.restrictScalars (𝓞 K))).toAddSubgroup : ℝ) - ∑ σ : K →+* ℂ, Real.log ‖σ (f u)‖ + ∑ σ : K →+* ℂ, Real.log (B σ)) / Module.finrank ℚ K := by sorry
