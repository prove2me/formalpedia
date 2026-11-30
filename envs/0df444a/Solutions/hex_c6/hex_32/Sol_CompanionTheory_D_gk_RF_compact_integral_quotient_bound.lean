-- Prove2me | solution 1 for CompanionTheory.D.gk.RF.compact_integral_quotient_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:34:24.699055+00:00
-- url     : https://prove2.me/submissions/ebcf821c-5468-43e6-aab0-d361e9a12795

import Definitions.hex_ba.hex_b0.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_IntegrableMulBc
import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_07.hex_1b.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_FiniteDimensionalFromLinearForms
import Theorems.hex_20.hex_72.Thm_CompanionTheory_D_gk_RF_sq_lintegral_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
open MeasureTheory Topology Filter Set
open scoped ENNReal Pointwise
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF
namespace CompanionTheory.D.gk.RF
theorem _root_.solution : CompactIntegralBoundedByQuotientNorm := by
  classical
  intro G _ _ _ _ _ _ _ _ μ _ Γ _ D hD hd B hB
  have hfin := hd _ (hB.mul hB.inv)
  refine ⟨μ B * hfin.toFinset.card, ENNReal.mul_ne_top hB.measure_lt_top.ne (by simp), fun f hf hΓ => ?_⟩
  have h1 := sq_lintegral_le (μ.restrict B) (θ := fun _ => 1) aemeasurable_const hf.aemeasurable
  simp only [one_mul, lintegral_const, Measure.restrict_apply_univ] at h1
  refine h1.trans ?_
  rw [mul_assoc]
  gcongr
  have hm : Measurable (B.indicator fun x => f x ^ 2) := (hf.pow_const 2).indicator hB.measurableSet
  rw [← lintegral_indicator hB.measurableSet, hD.lintegral_eq_tsum'', ← lintegral_tsum (f := fun (g : Γ) x => B.indicator (fun y => f y ^ 2) (g • x)) fun g =>
    (hm.comp (measurable_const_smul g)).aemeasurable, ← lintegral_const_mul _ (hf.pow_const 2)]
  refine lintegral_mono fun x => ?_
  by_cases h : ∃ g₀ : Γ, g₀ • x ∈ B
  · obtain ⟨g₀, h₀⟩ := h
    let s : Finset Γ := hfin.toFinset.preimage (fun g : Γ => (g : G) * (g₀ : G)⁻¹)
      ((mul_left_injective _).comp Subtype.val_injective).injOn
    rw [tsum_eq_sum (s := s) fun g hg => indicator_of_notMem (fun hgB => hg ?_) _]
    · refine (Finset.sum_le_card_nsmul _ _ (f x ^ 2) fun g _ => (indicator_le_self _ _ _).trans
        (le_of_eq (by rw [show g • x = (g : G) * x from rfl, hΓ g g.2]))).trans ?_
      rw [nsmul_eq_mul]
      gcongr
      exact Finset.card_le_card_of_injOn (fun g : Γ => (g : G) * (g₀ : G)⁻¹) (fun g hg => by
        simpa only [s, Finset.mem_coe, Finset.mem_preimage] using hg)
        ((mul_left_injective _).comp Subtype.val_injective).injOn
    · rw [Finset.mem_preimage, Set.Finite.mem_toFinset]
      refine ⟨⟨_, hgB, _, Set.inv_mem_inv.2 h₀, ?_⟩, Γ.mul_mem g.2 (Γ.inv_mem g₀.2)⟩
      show (g : G) * x * ((g₀ : G) * x)⁻¹ = _
      group
  · push Not at h
    simp [indicator_of_notMem (h _)]
end CompanionTheory.D.gk.RF
