-- Prove2me | Theorems.hex_1e.hex_28.Thm_GlobalTheory_ThK_Bot_Euler_euler_of_majorant
-- name    : GlobalTheory.ThK.Bot.Euler.euler_of_majorant
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T05:32:18.686262+00:00
-- url     : https://prove2.me/theorems/1e28c879-8646-53d8-91cd-d6daf5e7d63d
-- title:
--   Euler: euler of majorant
-- statement:
--   The Euler construction uses the euler of majorant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingIntegralUnfolding.lean#L23-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingIntegralUnfolding.lean#L23-L96

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_ff.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvIOneSubEInf
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_ef.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationTripleCompatible
import Definitions.hex_e5.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedProductUnitaryGroupStatement
import Definitions.hex_35.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftSchwartzCompactInvariantStatement
import Definitions.hex_b0.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftHaarIntegralConvergentStatement
import Definitions.hex_5f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftHaarIntegralFormulaStatement
import Definitions.hex_2f.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingHeightFunctionInvariantStatement
import Definitions.hex_f9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingHeightFunctionContinuousStatement
import Definitions.hex_13.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingIntegralUnfolding
import Theorems.hex_2a.hex_be.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_pf
import Theorems.hex_33.hex_f4.Thm_Formalism_FourierDecayAlt_P_Mx7_pf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot GlobalTheory.ThK.ConeEuler
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Bot GlobalTheory.ThK.Bot.Euler

theorem GlobalTheory.ThK.Bot.Euler.euler_of_majorant {X V Ya : Type} {Yf : V → Type} [Group X] [Group Ya] [∀ v, Group (Yf v)]
    [TopologicalSpace X] [TopologicalSpace Ya] [∀ v, TopologicalSpace (Yf v)] [Countable V]
    [MeasurableSpace X] [MeasurableSpace Ya] [∀ v, MeasurableSpace (Yf v)]
    [BorelSpace X] [BorelSpace Ya] [∀ v, BorelSpace (Yf v)] [IsTopologicalGroup X] [IsTopologicalGroup Ya]
    [∀ v, IsTopologicalGroup (Yf v)] [LocallyCompactSpace X] [LocallyCompactSpace Ya] [∀ v, LocallyCompactSpace (Yf v)]
    [SecondCountableTopology X] [SecondCountableTopology Ya] [∀ v, SecondCountableTopology (Yf v)] [T2Space Ya]
    {pa : X →* Ya} {pf : ∀ v, X →* Yf v} {K : ∀ v, Subgroup (Yf v)}
    (h : GlobalTheory.RestrMeas.IsRestrGroup (W := Unit) (fun _ => pa) pf K) (μ : Measure X) [μ.IsHaarMeasure]
    (μa : Measure Ya) [μa.IsHaarMeasure] (μf : ∀ v, Measure (Yf v)) [∀ v, (μf v).IsHaarMeasure]
    (h1 : ∀ v, μf v (K v) = 1) :
    ∃ c : ℝ≥0, c ≠ 0 ∧ ∀ (S₀ : Finset V) (G : X → ℂ) (ga : Ya → ℂ) (gf : ∀ v, Yf v → ℂ) (A : X → ℝ≥0∞) (a : Ya → ℝ≥0∞)
      (b : ∀ v, Yf v → ℝ≥0∞), Measurable ga → (∀ v, Measurable (gf v)) → Measurable a → (∀ v, Measurable (b v)) →
      (∀ y, ‖ga y‖ₑ ≤ a y) → (∀ v y, ‖gf v y‖ₑ ≤ b v y) → (∀ y, a y ≠ 0) → (∀ v, ∀ y ∈ K v, b v y = 1) →
      (∀ v ∉ S₀, ∀ y ∈ K v, gf v y = 1) →
      (∀ (T : Finset V) x, S₀ ⊆ T → (∀ v ∉ T, pf v x ∈ K v) → G x = ga (pa x) * ∏ v ∈ T, gf v (pf v x)) →
      (∀ (T : Finset V) x, (∀ v ∉ T, pf v x ∈ K v) → A x = a (pa x) * ∏ v ∈ T, b v (pf v x)) →
      ∫⁻ x, A x ∂μ ≠ ⊤ →
      ∃ P : ℂ, HasProd (fun v => ∫ y, gf v y ∂μf v) P ∧ ∫ x, G x ∂μ = c * (∫ y, ga y ∂μa) * P := by sorry
