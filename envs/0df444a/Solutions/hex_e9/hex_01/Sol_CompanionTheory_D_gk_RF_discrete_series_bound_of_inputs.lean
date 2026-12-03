-- Prove2me | solution 1 for CompanionTheory.D.gk.RF.discrete_series_bound_of_inputs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T08:01:23.422991+00:00
-- url     : https://prove2.me/submissions/ac6d19ec-a1e7-48c3-86ca-c7cd1b6030b1

import Definitions.hex_ba.hex_b0.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_IntegrableMulBc
import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_07.hex_1b.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_FiniteDimensionalFromLinearForms
import Theorems.hex_dd.hex_f5.Thm_CompanionTheory_D_gk_RF_young_convolution_inequality
import Theorems.hex_f4.hex_d6.Thm_CompanionTheory_D_gk_RF_near_cusp_measure_estimate
import Theorems.hex_1e.hex_29.Thm_CompanionTheory_D_gk_RF_uniform_continuity_estimate
import Theorems.hex_ba.hex_e1.Thm_CompanionTheory_D_gk_RF_approximation_of_square_identity
import Theorems.hex_4e.hex_e6.Thm_CompanionTheory_D_gk_RF_far_from_cusp_estimate
import Theorems.hex_ec.hex_bd.Thm_CompanionTheory_D_gk_RF_near_cusp_estimate
import Theorems.hex_6b.hex_94.Thm_CompanionTheory_D_gk_RF_exists_small
import Theorems.hex_b0.hex_a2.Thm_CompanionTheory_D_gk_RF_add_sq_le
import Theorems.hex_77.hex_91.Thm_CompanionTheory_D_gk_RF_integrable_mul_bc
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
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
open MeasureTheory Topology Filter Set
open scoped ENNReal Pointwise
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF
namespace CompanionTheory.D.gk.RF
theorem _root_.solution : Core := by
  intro G _ _ _ _ _ _ _ _ μ _ _ Γ _ D hD hd φ O hφ hO h0 hcusp
  obtain ⟨α, hc, hs, hα0, hap⟩ := approximation_of_square_identity G μ φ O hφ hO h0 8⁻¹ (by norm_num)
  have hα : Integrable α μ := hc.integrable_of_hasCompactSupport hs
  obtain ⟨B, hB, hU⟩ := uniform_continuity_estimate G α hc hs
  obtain ⟨e, he, heB⟩ := exists_small (hB.measure_lt_top (μ := μ)).ne
  obtain ⟨U, hU1, hUe⟩ := hU e he
  obtain ⟨C, hC, hCx⟩ := hcusp U hU1
  obtain ⟨e₂, he₂, he₂C⟩ := exists_small (hC.measure_lt_top (μ := μ)).ne
  obtain ⟨m, p, hp⟩ := near_cusp_estimate G μ Γ D hD hd α hc hs C hC (ENNReal.ofReal e₂) (by simpa using he₂)
  refine ⟨m, α, p, hc, hs, fun h hh hfin hz => ?_⟩
  obtain ⟨hhc, M, hM⟩ := hh.1
  obtain ⟨hZm, hZ⟩ := near_cusp_measure_estimate G μ Γ D hD C hC
  set Z := {x | ∃ γ ∈ Γ, γ * x ∈ C}
  set S := sq μ D h with hS
  have hf : Measurable fun y => ‖h y‖ₑ := hhc.measurable.enorm
  have hfΓ : LInv Γ fun y => ‖h y‖ₑ := fun g hg y => by simp only [hh.2.1 g hg]
  have hm2 : Measurable fun p : G × G => ‖h (p.1 * p.2)‖ₑ := hf.comp measurable_mul
  let θ₁ : G → ℝ≥0∞ := fun y => ‖φ y - α y‖ₑ
  let θ₂ : G → ℝ≥0∞ := B.indicator fun _ => ENNReal.ofReal e
  have hθ₁ : AEMeasurable θ₁ μ := (hφ.sub hα).aestronglyMeasurable.enorm
  have hθ₂ : Measurable θ₂ := measurable_const.indicator hB.measurableSet
  have i₁ : ∫⁻ y, θ₁ y ∂μ ≤ 8⁻¹ := by
    refine (ofReal_integral_norm_eq_lintegral_enorm (hφ.sub hα)).symm.trans_le ?_
    refine (ENNReal.ofReal_le_ofReal hap).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
  have i₂ : ∫⁻ y, θ₂ y ∂μ ≤ 8⁻¹ := by
    rw [lintegral_indicator_const hB.measurableSet]; exact heB
  let r₁ : G → ℝ≥0∞ := fun x => (∫⁻ y, θ₁ y * ‖h (x * y)‖ₑ ∂μ) ^ 2
  let r₂ : G → ℝ≥0∞ := fun x => (∫⁻ y, θ₂ y * ‖h (x * y)‖ₑ ∂μ) ^ 2
  have y₁ : ∫⁻ x in D, r₁ x ∂μ ≤ 8⁻¹ ^ 2 * S := (young_convolution_inequality G μ Γ D hD _ θ₁ hf hθ₁ hfΓ).trans (by gcongr; rfl)
  have y₂ : ∫⁻ x in D, r₂ x ∂μ ≤ 8⁻¹ ^ 2 * S :=
    (young_convolution_inequality G μ Γ D hD _ θ₂ hf hθ₂.aemeasurable hfΓ).trans (by gcongr; rfl)
  have hr₂ : Measurable r₂ := (((hθ₂.comp measurable_snd).mul hm2).lintegral_prod_right').pow_const 2
  have pt : ∀ x, ‖h x‖ₑ ^ 2 ≤ 2 * (Z.indicator (fun _ => ENNReal.ofReal e₂ * S) x + r₂ x + r₁ x) := by
    intro x
    have hc' : Continuous fun y => h (x * y) := hhc.comp (continuous_const.mul continuous_id)
    have e1 : h x = ∫ y, α y * h (x * y) ∂μ + ∫ y, (φ y - α y) * h (x * y) ∂μ := by
      rw [← integral_add (integrable_mul_bc hα hc' fun _ => hM _) (integrable_mul_bc (φ := fun y => φ y - α y) (hφ.sub hα) hc' fun _ => hM _),
        hh.2.2 x]
      congr 1; funext y; ring
    have b1 : ‖∫ y, (φ y - α y) * h (x * y) ∂μ‖ₑ ^ 2 ≤ r₁ x := by
      refine pow_le_pow_left' ?_ 2
      exact (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (by simp only [enorm_mul, θ₁]))
    have b2 : ‖∫ y, α y * h (x * y) ∂μ‖ₑ ^ 2 ≤ Z.indicator (fun _ => ENNReal.ofReal e₂ * S) x + r₂ x := by
      rcases hCx x with hx | hx
      · rw [indicator_of_mem (show x ∈ Z from hx)]
        obtain ⟨γ, hγ, hγx⟩ := hx
        have := hp h hh.1 hh.2.1 hz _ hγx
        simp only [mul_assoc, hh.2.1 γ hγ] at this
        exact this.trans le_self_add
      · refine le_trans ?_ le_add_self
        refine pow_le_pow_left' ?_ 2
        refine (far_from_cusp_estimate G μ φ α Γ O U B e hc hs hα0 hB hUe x hx h hh).trans (le_of_eq ?_)
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hB.measurableSet]
        congr 1; funext y
        by_cases hy : y ∈ B <;> simp [θ₂, hy]
    rw [e1]
    refine (pow_le_pow_left' (enorm_add_le _ _) 2).trans ((add_sq_le _ _).trans ?_)
    gcongr
  have tot : S ≤ 2 * (8⁻¹ * S + 8⁻¹ ^ 2 * S + 8⁻¹ ^ 2 * S) := by
    refine (lintegral_mono pt).trans ?_
    rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left
      (f := fun a => Z.indicator (fun _ => ENNReal.ofReal e₂ * S) a + r₂ a) ((measurable_const.indicator hZm).add hr₂),
      lintegral_add_left (measurable_const.indicator hZm), lintegral_indicator_const hZm,
      Measure.restrict_apply hZm, inter_comm]
    refine mul_le_mul_right (add_le_add (add_le_add ?_ y₂) y₁) 2
    calc ENNReal.ofReal e₂ * S * μ (D ∩ Z) ≤ ENNReal.ofReal e₂ * S * μ C := by gcongr
      _ = ENNReal.ofReal e₂ * μ C * S := by ring
      _ ≤ _ := by gcongr
  lift S to NNReal using hfin with S' hS'
  have tot' : (S' : ℝ) ≤ 2 * (8⁻¹ * S' + 8⁻¹ ^ 2 * S' + 8⁻¹ ^ 2 * S') := by
    have := ENNReal.toReal_mono (by finiteness) tot
    rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)] at this
    simpa using this
  have : (S' : ℝ) = 0 := le_antisymm (by nlinarith [S'.2]) S'.2
  exact_mod_cast this
end CompanionTheory.D.gk.RF
