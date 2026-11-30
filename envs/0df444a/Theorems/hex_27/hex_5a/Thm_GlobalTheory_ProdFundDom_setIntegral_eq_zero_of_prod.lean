-- Prove2me | Theorems.hex_27.hex_5a.Thm_GlobalTheory_ProdFundDom_setIntegral_eq_zero_of_prod
-- name    : GlobalTheory.ProdFundDom.setIntegral_eq_zero_of_prod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:57:46.751126+00:00
-- url     : https://prove2.me/theorems/275aa21c-d4fc-5196-8f15-18c80cf32779
-- title:
--   Prod Fund Dom: set Integral eq zero of prod
-- statement:
--   The Prod Fund Dom construction uses the set Integral eq zero of prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnimodularQuotientIntegralFormula.lean#L55-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnimodularQuotientIntegralFormula.lean#L55-L114

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_fa.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnimodularQuotientIntegralFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.ProdFundDom

theorem GlobalTheory.ProdFundDom.setIntegral_eq_zero_of_prod : ∀ (G T L : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [LocallyCompactSpace T] [SecondCountableTopology T] [T2Space T]
    [MeasurableSpace T] [BorelSpace T]
    [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [LocallyCompactSpace L] [SecondCountableTopology L] [T2Space L]
    [MeasurableSpace L] [BorelSpace L]
    (φ : T × L ≃ₜ* G) (Γ : Subgroup G) (ΓT : Subgroup T) (ΓL : Subgroup L) [DiscreteTopology ΓT],
    (∀ p : T × L, φ p ∈ Γ ↔ p.1 ∈ ΓT ∧ p.2 ∈ ΓL) →
    ∀ (A : G → ℂ) (a : L → ℂ), (∀ p : T × L, A (φ p) = a p.2) →
    (∀ (μ : Measure G) (𝓕 : Set G), μ.IsHaarMeasure → IsFundamentalDomain Γ 𝓕 μ →
      IntegrableOn A 𝓕 μ ∧ ∫ m in 𝓕, A m ∂μ = 0) →
    ∀ (μ₁ : Measure L) (𝓕₁ : Set L), μ₁.IsHaarMeasure → IsFundamentalDomain ΓL 𝓕₁ μ₁ →
      IntegrableOn a 𝓕₁ μ₁ ∧ ∫ m in 𝓕₁, a m ∂μ₁ = 0 := by sorry
