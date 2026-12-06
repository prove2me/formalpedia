-- Prove2me | Theorems.hex_25.hex_e9.Thm_GlobalTheory_T_unimodular_quotient_integral_formula
-- name    : GlobalTheory.T.unimodular_quotient_integral_formula
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:33:00.762591+00:00
-- url     : https://prove2.me/theorems/25e9f46c-83c1-5826-875f-ccfd6afaf776
-- title:
--   T: unimodular quotient integral formula
-- statement:
--   The T construction uses the unimodular quotient integral formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnimodularQuotientIntegralFormulaStatement.lean#L17-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnimodularQuotientIntegralFormulaStatement.lean#L17-L29

import Mathlib
import Definitions.hex_fa.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnimodularQuotientIntegralFormula
import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_ca.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneOrthogonalGramRestrictionStatement
import Definitions.hex_44.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConstAlong
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_80.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnimodularQuotientIntegralFormulaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unimodular_quotient_integral_formula : ∀ (G T L : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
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
