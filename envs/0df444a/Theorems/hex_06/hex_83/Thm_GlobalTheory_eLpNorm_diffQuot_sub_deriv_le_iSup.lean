-- Prove2me | Theorems.hex_06.hex_83.Thm_GlobalTheory_eLpNorm_diffQuot_sub_deriv_le_iSup
-- name    : GlobalTheory.eLpNorm_diffQuot_sub_deriv_le_iSup
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:20:04.588555+00:00
-- url     : https://prove2.me/theorems/06835ca6-18b7-5750-9d47-baf54d7ee835
-- title:
--   Global Theory: e Lp Norm diff Quot sub deriv le i Sup
-- statement:
--   The Global Theory construction uses the e Lp Norm diff Quot sub deriv le i Sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlowDerivativeIntegralByParts.lean#L18-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlowDerivativeIntegralByParts.lean#L18-L124

import Mathlib
import Definitions.hex_98.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlowDerivativeIntegralByParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ENNReal
open GlobalTheory

theorem GlobalTheory.eLpNorm_diffQuot_sub_deriv_le_iSup {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [SecondCountableTopology H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure H) [μ.IsHaarMeasure] (𝓕 : Set H) (γ : Multiplicative ℝ →* H) (hγ : Continuous γ)
    (f f₁ : H → ℂ) (hder : ∀ x, HasDerivAt (fun t : ℝ => f (x * γ (Multiplicative.ofAdd t))) (f₁ x) 0)
    (hf₁ : Continuous f₁) (t : ℝ) (ht : t ≠ 0) :
    eLpNorm (fun x => (t : ℂ)⁻¹ * (f (x * γ (Multiplicative.ofAdd t)) - f x) - f₁ x) 2 (μ.restrict 𝓕) ≤
      ⨆ s ∈ Set.uIcc 0 t, eLpNorm (fun x => f₁ (x * γ (Multiplicative.ofAdd s)) - f₁ x) 2 (μ.restrict 𝓕) := by sorry
