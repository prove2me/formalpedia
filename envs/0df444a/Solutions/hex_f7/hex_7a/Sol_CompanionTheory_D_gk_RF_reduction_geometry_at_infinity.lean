-- Prove2me | solution 1 for CompanionTheory.D.gk.RF.reduction_geometry_at_infinity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:52:27.810379+00:00
-- url     : https://prove2.me/submissions/e8474bff-2f6a-4478-8594-2e37c09027ca

import Definitions.hex_e4.hex_59.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_NilpotentSubgroupRepresentation
import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_b1.hex_ad.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_SecondOrderExpAtInfinitePlace
import Theorems.hex_4c.hex_3a.Thm_CompanionTheory_D_gk_RF_atV_zero
import Theorems.hex_a8.hex_8e.Thm_CompanionTheory_D_gk_RF_exists_kappa
import Theorems.hex_47.hex_ad.Thm_CompanionTheory_D_gk_RF_Covers_mono
import Theorems.hex_20.hex_52.Thm_CompanionTheory_D_gk_RF_mem_perp_spanC
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Matrix MeasureTheory NumberField Topology
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF
open Formalism.MainNotions.S Formalism.L2.SG.ProjRows
variable (I : AutInst)
namespace CompanionTheory.D.gk.RF
theorem _root_.solution : Gap → ShortIsot → CovSpan → CovPerp → Mahler → NCover → GeoInf := by
  intro hGap hSI hCS hCP hMa hNC I M hM U hU
  obtain ⟨κ, hκ, hκU⟩ := exists_kappa I hU
  obtain ⟨s₁, hs₁, hSI⟩ := hSI I
  obtain ⟨C₁, hC₁, hCS⟩ := hCS I
  obtain ⟨C₂, hC₂, hCP⟩ := hCP I
  obtain ⟨C₃, hC₃, hNC⟩ := hNC I M hM
  set s₀ := min s₁ 1
  have hs₀ : 0 < s₀ := lt_min hs₁ one_pos
  obtain ⟨η, hη, hη1, hηa, hηb, hηc⟩ : ∃ η : ℝ, 0 < η ∧ η < 1 ∧ 2 * C₁ * η ≤ 1 ∧ (C₁ + C₂) * η ≤ 1 ∧
      C₃ * ((C₁ + C₂) * η) ≤ κ := by
    have t : ∀ a : ℝ, Filter.Tendsto (fun η : ℝ => a * η) (𝓝[>] 0) (𝓝 0) := fun a => by
      simpa using ((continuous_const_mul a).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    obtain ⟨η, h0, h1, h2, h3, h4⟩ := (Filter.Eventually.and (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))
      (((t 1).eventually (gt_mem_nhds one_pos)).and (((t (2 * C₁)).eventually (ge_mem_nhds one_pos)).and
      (((t (C₁ + C₂)).eventually (ge_mem_nhds one_pos)).and ((t (C₃ * (C₁ + C₂))).eventually (ge_mem_nhds hκ)))))).exists
    exact ⟨η, h0, by simpa using h1, h2, h3, by rwa [← mul_assoc]⟩
  have he : 0 < s₀ * η ^ (I.n + 1) := by positivity
  obtain ⟨C, hC, hMa⟩ := hMa I M hM (C₂ / (s₀ * η ^ (I.n + 1)))
  refine ⟨C, hC, fun y => ?_⟩
  by_cases hc : ∃ u ∈ IntV I, u ≠ 0 ∧ ‖vecAt I y u‖ ≤ s₀ * η ^ (I.n + 1)
  · right
    obtain ⟨t, ht, hts, d, w, hd, hw, hne, hall⟩ := hGap I.E I.n (IntV I) (fun u => ‖vecAt I y u‖) s₀ η hs₀ hη hη1 hc
    have ht1 : t ≤ 1 := hts.trans (min_le_right _ _)
    have hs : η * t ≤ s₁ := (mul_le_of_le_one_left ht.le hη1.le).trans (hts.trans (min_le_left _ _))
    have hI : Isot I.J (Submodule.span I.E (Set.range w)) := Submodule.span_le.2 (by
      rintro _ ⟨j, rfl⟩
      exact mem_perp_spanC fun i => hSI y _ (hw i).1 _ (hw j).1 ((hw i).2.trans hs) ((hw j).2.trans hs))
    have c1 := hCS y d w (η * t) hd (by positivity) hw
    have c2 := hCP y _ _ t ht (by nlinarith) c1 fun u hu hn => by
      by_contra h
      exact hn (hall u hu (not_le.1 h).le)
    have hρ : η * t * (C₁ * (η * t) + C₂ / t) ≤ (C₁ + C₂) * η := by
      have e : η * t * (C₁ * (η * t) + C₂ / t) = C₁ * η * (η * t * t) + C₂ * η := by field_simp
      have : η * t * t ≤ 1 := mul_le_one₀ (mul_le_one₀ hη1.le ht.le ht1) ht.le ht1
      have := mul_le_of_le_one_right (by positivity : 0 ≤ C₁ * η) this
      rw [e]; linarith
    refine ⟨_, hne, hI, fun m hm => ?_⟩
    obtain ⟨γ, h1, h2, h3⟩ := hNC y d w (η * t) (C₁ * (η * t) + C₂ / t) hd (by positivity) (by positivity)
      (hρ.trans hηb) hw hI (c1.mono (le_add_of_nonneg_right (by positivity)))
      (c2.mono (le_add_of_nonneg_left (by positivity))) m hm
    exact ⟨γ, h1, h2, hκU _ fun v i j =>
      (h3 v i j).trans ((mul_le_mul_of_nonneg_left hρ hC₃.le).trans hηc)⟩
  · left
    push Not at hc
    have c0 : Covers I y ⊥ 0 := fun b hb => ⟨0, fun _ => isIntegral_zero, Submodule.zero_mem _, by
      have h0 : ∀ v, atV I v 0 = 0 := atV_zero I
      have hb0 : ∀ v, b v = 0 := fun v => by
        have := hb v
        simpa [Wv, h0] using this
      have : (fun v => uMat (y v)⁻¹ *ᵥ b v) - vecAt I y 0 = 0 := by
        funext v; simp [vecAt, hb0, h0]
      rw [this, norm_zero]⟩
    have c2 := hCP y ⊥ 0 _ he (by linarith) c0 fun u hu hn => (hc u hu fun h => hn (by simp [h])).le
    have e : perp I.J (⊥ : Submodule I.E (Fin I.n → I.E)) = ⊤ := eq_top_iff.2 fun z _ w hw => by
      rw [(Submodule.mem_bot I.E).1 hw]; simp [hf]
    exact hMa y (e ▸ c2)
end CompanionTheory.D.gk.RF
