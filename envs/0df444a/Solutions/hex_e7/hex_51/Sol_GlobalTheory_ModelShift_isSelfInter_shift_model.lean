-- Prove2me | solution 1 for GlobalTheory.ModelShift.isSelfInter_shift_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T19:12:04.090371+00:00
-- url     : https://prove2.me/submissions/35a6b87d-880f-4f79-8467-064a6b8866dc

import Mathlib
import Definitions.hex_16.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ArBirational_e57ed7bed4c64c7a
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_33.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BijectiveCompAlgebraMap
import Definitions.hex_86.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericallySmoothModel
import Definitions.hex_eb.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AnalyticWeightLinearComb
import Definitions.hex_42.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SelfIntersectionShift
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_32.hex_87.Thm_GlobalTheory_CxPts_secondCountableTopology_of_isProjOver
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_a9.hex_90.Thm_GlobalTheory_IsGradedMap_shift
import Theorems.hex_b2.hex_71.Thm_GlobalTheory_IsHilbertPoly_shift
import Theorems.hex_7d.hex_b9.Thm_GlobalTheory_ModelCharts_genSmooth_model
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_dd.hex_07.Thm_GlobalTheory_TwistTop_bijective_comp_algebraMap
import Theorems.hex_2f.hex_b2.Thm_GlobalTheory_TwistTop_exists_homeomorph
import Theorems.hex_aa.hex_b6.Thm_GlobalTheory_TwistTop_isSelfInter_shift
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_c1.hex_6b.Thm_GlobalTheory_chernInt_transfer
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.ModelShift
namespace GlobalTheory.ModelShift
theorem _root_.solution : GlobalTheory.Published.ArCalc → GlobalTheory.Published.ArDegree → ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (M : TrueGeo.Model Y) (L : HermLB M.p) (Δ : Y.Dv) (r : (L.B.pull M.j).ι → Y.Fnˣ), Presents Δ (L.B.pull M.j) r → ∀ (t : (𝓞 F →+* ℂ) → ℝ) (ht : ∀ σ, t ((starRingEnd ℂ).comp σ) = t σ) (a : ℝ), (haveI := M.ar.isIntegral; L.IsSelfInter a) → (haveI := M.ar.isIntegral; (L.shift t ht).IsSelfInter (a + ((Y.dim : ℝ) + 1) * (Y.inter (fun _ => Δ) : ℝ) * ∑ σ : F →+* ℂ, t (σ.comp (algebraMap (𝓞 F) F)))) := by
  intro hc hd F _ _ Y M L Δ r hr t ht a ha
  have := M.ar.isIntegral
  let E := Equiv.ofBijective _ (TwistTop.bijective_comp_algebraMap F)
  have key (σ : F →+* ℂ) : (L.φ (σ.comp (algebraMap (𝓞 F) F))).chernInt Y.dim Set.univ (fun _ => 1) =
      (Y.inter (fun _ => Δ) : ℝ) := by
    obtain ⟨Φ, hΦ⟩ := TwistTop.exists_homeomorph F Y M σ
    have := CxPts.secondCountableTopology_of_isProjOver (σ.comp (algebraMap (𝓞 F) F)) M.ar.isProjOver
    obtain ⟨h₁, h₂⟩ := GlobalTheory.chernInt_transfer _ _ _ _ M.p Y.str _ σ Y.dim M.j Φ hΦ
      (GlobalTheory.ModelCharts.genSmooth_model F Y M _) inferInstance _ _ (L.cInf _)
    exact h₂.symm.trans (hd.2 F Y σ Δ _ r hr _ h₁).2
  have e₁ : ∑ᶠ τ, t τ * (L.φ τ).chernInt Y.dim Set.univ (fun _ => 1) =
      (Y.inter (fun _ => Δ) : ℝ) * ∑ σ : F →+* ℂ, t (σ.comp (algebraMap (𝓞 F) F)) := by
    rw [← finsum_comp_equiv E, finsum_eq_sum_of_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [show (L.φ (E σ)).chernInt Y.dim Set.univ (fun _ => 1) = _ from key σ, mul_comm]
    rfl
  have h := TwistTop.isSelfInter_shift hc.1 hc.2.1 _ _ _ _ M.ar L a t ht ha
  rw [e₁, ← mul_assoc] at h
  exact h
end GlobalTheory.ModelShift
