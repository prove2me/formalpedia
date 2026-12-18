-- Prove2me | solution 1 for GlobalTheory.ThKL2Der.tendsto_eLpNorm_difference_quotient_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T04:55:58.764567+00:00
-- url     : https://prove2.me/submissions/5344b387-be1e-498d-bf53-c5c0e7eb0070

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_cf.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareIntegrabilityStatement
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_ca.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTop
import Definitions.hex_74.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainFlowIntegralIdentityStatement
import Definitions.hex_97.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlowDerivativeIntegralByPartsStatement
import Definitions.hex_54.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleGlobalStatementStatement
import Definitions.hex_03.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleGlobalStatementSecondStatement
import Definitions.hex_cb.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedThetaLocalIntegralIdentityStatement
import Definitions.hex_c6.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaL2DerivativeMatched
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_80.hex_89.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_hsq
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_a5.hex_f4.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hsq
import Theorems.hex_fa.hex_cf.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hinv
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_64.hex_dd.Thm_GlobalTheory_FlatNorm_Generates_restrict
import Theorems.hex_51.hex_17.Thm_GlobalTheory_FunObj_SquareTriple_of_forall
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at
import Theorems.hex_72.hex_8a.Thm_GlobalTheory_T_flow_derivative_integral_by_parts
import Theorems.hex_dc.hex_52.Thm_GlobalTheory_T_fundamental_domain_flow_integral_identity
import Theorems.hex_6b.hex_d5.Thm_GlobalTheory_WeilMul_CommV_restrict
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ThKL2Der
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open MeasureTheory Filter Topology
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
namespace GlobalTheory.ThKL2Der
theorem _root_.solution (μ : Measure H) [μ.IsHaarMeasure] (Γ : Subgroup H) [Countable Γ] (𝓕 : Set H)
    (h𝓕 : IsFundamentalDomain Γ 𝓕 μ) (γ : Multiplicative ℝ →* H) (hγ : Continuous γ)
    (f f₁ : H → ℂ) (hder : ∀ x, HasDerivAt (fun t : ℝ => f (x * γ (Multiplicative.ofAdd t))) (f₁ x) 0)
    (hc : Continuous f₁) (hinv : ∀ g ∈ Γ, ∀ x, f₁ (g * x) = f₁ x)
    (hsq : IntegrableOn (fun x => ‖f₁ x‖ ^ 2) 𝓕 μ) :
    Tendsto (fun t : ℝ => eLpNorm (fun x => (t : ℂ)⁻¹ * (f (x * γ (Multiplicative.ofAdd t)) - f x) - f₁ x) 2
      (μ.restrict 𝓕)) (𝓝[≠] 0) (𝓝 0) := by
  set N : ℝ → ENNReal := fun s => eLpNorm (fun x => f₁ (x * γ (Multiplicative.ofAdd s)) - f₁ x) 2 (μ.restrict 𝓕)
  have hN : Tendsto N (𝓝 0) (𝓝 0) := GlobalTheory.T.fundamental_domain_flow_integral_identity μ Γ 𝓕 h𝓕 γ hγ f₁ hc hinv hsq
  have hS : Tendsto (fun t : ℝ => ⨆ s ∈ Set.uIcc 0 t, N s) (𝓝[≠] 0) (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    have h1 := (ENNReal.tendsto_nhds_zero.1 hN) ε hε
    obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1 h1
    refine eventually_nhdsWithin_of_eventually_nhds (Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun t ht => ?_⟩)
    refine iSup₂_le fun s hs => hδs ?_
    have hst : |s| ≤ |t| := by
      rcases Set.mem_uIcc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact abs_le_abs h2 (by linarith)
      · exact (abs_le_abs (show s ≤ -t by linarith) (by linarith)).trans_eq (abs_neg t)
    rw [Real.dist_eq, sub_zero] at ht ⊢
    exact lt_of_le_of_lt hst ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hS (Eventually.of_forall fun _ => zero_le') ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact GlobalTheory.T.flow_derivative_integral_by_parts μ 𝓕 γ hγ f f₁ hder hc t ht
end GlobalTheory.ThKL2Der
