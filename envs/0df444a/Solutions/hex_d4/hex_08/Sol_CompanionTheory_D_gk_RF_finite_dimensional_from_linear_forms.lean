-- Prove2me | solution 1 for CompanionTheory.D.gk.RF.finite_dimensional_from_linear_forms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:34:30.847033+00:00
-- url     : https://prove2.me/submissions/9041d47e-5a82-4d5f-bf67-1227e4233e5f

import Definitions.hex_ba.hex_b0.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_IntegrableMulBc
import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_07.hex_1b.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_FiniteDimensionalFromLinearForms
import Theorems.hex_77.hex_91.Thm_CompanionTheory_D_gk_RF_integrable_mul_bc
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
theorem _root_.solution : FiniteDimensionalFromLinearForms := by
  intro G _ _ _ _ _ _ _ _ μ _ Γ D φ hφ ⟨m, α, p, hc, hs, hdet⟩ S hS
  have hα : Integrable α μ := hc.integrable_of_hasCompactSupport hs
  have hi : ∀ {θ h : G → ℂ}, Integrable θ μ → BC h → ∀ x, Integrable (fun y => θ y * h (x * y)) μ :=
    fun hθ ⟨h1, _, hM⟩ x => integrable_mul_bc hθ (h1.comp (continuous_const.mul continuous_id)) fun _ => hM _
  let H₂ : Submodule ℂ (G → ℂ) :=
    { carrier := {h | IsRep μ φ Γ h ∧ MemLp h 2 (μ.restrict D)}
      add_mem' := fun {a b} ha hb => by
        obtain ⟨M, hM⟩ := ha.1.1.2
        obtain ⟨M', hM'⟩ := hb.1.1.2
        refine ⟨⟨⟨ha.1.1.1.add hb.1.1.1, M + M', fun x => norm_add_le_of_le (hM x) (hM' x)⟩,
          fun g hg x => by simp only [Pi.add_apply, ha.1.2.1 g hg, hb.1.2.1 g hg], fun x => ?_⟩, ha.2.add hb.2⟩
        simp only [Pi.add_apply, mul_add]
        rw [integral_add (hi hφ ha.1.1 x) (hi hφ hb.1.1 x), ← ha.1.2.2, ← hb.1.2.2]
      zero_mem' := ⟨⟨⟨continuous_const, 0, by simp⟩, fun _ _ _ => rfl, by simp⟩, MemLp.zero⟩
      smul_mem' := fun c a ha => by
        obtain ⟨M, hM⟩ := ha.1.1.2
        refine ⟨⟨⟨ha.1.1.1.const_smul c, ‖c‖ * M, fun x => by
          rw [Pi.smul_apply, norm_smul]; exact mul_le_mul_of_nonneg_left (hM x) (norm_nonneg _)⟩,
          fun g hg x => by simp only [Pi.smul_apply, ha.1.2.1 g hg], fun x => ?_⟩, ha.2.const_smul c⟩
        simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
        rw [integral_const_mul, ← ha.1.2.2] }
  let r : H₂ →ₗ[ℂ] Lp ℂ 2 (μ.restrict D) :=
    { toFun := fun h => h.2.2.toLp _
      map_add' := fun a b => MemLp.toLp_add _ _
      map_smul' := fun c a => MemLp.toLp_const_smul c _ }
  let l : H₂ →ₗ[ℂ] (Fin m → ℂ) :=
    { toFun := fun h i => ∫ y, α y * h.1 (p i * y) ∂μ
      map_add' := fun a b => funext fun i => by
        simp only [Submodule.coe_add, Pi.add_apply, mul_add]
        exact integral_add (hi hα a.2.1.1 _) (hi hα b.2.1.1 _)
      map_smul' := fun c a => funext fun i => by
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, RingHom.id_apply]
        exact integral_const_mul _ _ }
  have hker : LinearMap.ker l ≤ LinearMap.ker r := fun h hh => by
    have hfin : sq μ D h.1 ≠ ∞ := by
      have := (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top two_ne_zero (by simp) h.2.2.2).ne
      simpa [sq] using this
    have h0 := hdet h.1 h.2.1 hfin fun i => congrFun hh i
    rw [sq, lintegral_eq_zero_iff (h.2.1.1.1.measurable.enorm.pow_const 2)] at h0
    refine (Lp.eq_zero_iff_ae_eq_zero).2 (h.2.2.coeFn_toLp.trans ?_)
    filter_upwards [h0] with x hx
    simpa using hx
  have hfd : FiniteDimensional ℂ (LinearMap.range r) := by
    have : FiniteDimensional ℂ (H₂ ⧸ LinearMap.ker l) := l.quotKerEquivRange.symm.finiteDimensional
    rw [← Submodule.range_liftQ _ r hker]
    infer_instance
  refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range r) fun F hF => ?_
  refine (LinearMap.range r).closed_of_finiteDimensional.closure_subset_iff.2 ?_ (hS F hF)
  rintro F' ⟨h, hh, hae⟩
  exact ⟨⟨h, hh, (memLp_congr_ae hae).1 (Lp.memLp F')⟩, Lp.ext ((MemLp.coeFn_toLp
    ((memLp_congr_ae hae).1 (Lp.memLp F'))).trans hae.symm)⟩
end CompanionTheory.D.gk.RF
