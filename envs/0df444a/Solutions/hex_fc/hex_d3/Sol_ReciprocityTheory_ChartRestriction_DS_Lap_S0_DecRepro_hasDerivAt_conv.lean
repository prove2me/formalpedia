-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecRepro.hasDerivAt_conv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:14:23.274037+00:00
-- url     : https://prove2.me/submissions/abd38dc4-d31a-4427-a82f-16c7203cd3b6

import Definitions.hex_7d.hex_d0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_IfaceSt
import Definitions.hex_fd.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_ConjTransposeEqOfInG
import Definitions.hex_8a.hex_7d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_DecRepro
import Theorems.hex_fd.hex_74.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecRepro_hasDerivAt_exp_neg
import Theorems.hex_be.hex_22.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecRepro_kerD_smooth
import Theorems.hex_45.hex_a2.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecRepro_integrable_ker
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_bd.hex_e6.Thm_ReciprocityTheory_ChartRestriction_DS_S7_continuous_toM
import Theorems.hex_82.hex_7a.Thm_ReciprocityTheory_ChartRestriction_DS_S7_range_toM
import Theorems.hex_2d.hex_8d.Thm_ReciprocityTheory_ChartRestriction_DS_exp_add_smul
import Theorems.hex_fa.hex_ae.Thm_ReciprocityTheory_ChartRestriction_DS_exp_smul_mem_UJset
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
import Theorems.hex_a3.hex_1b.Thm_UpperTheory_Reformulated_B_Qk16_isClosedEmbedding_toM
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
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecRepro
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecRepro
theorem _root_.solution (ν : Measure (S7.UJ ε)) [ν.IsHaarMeasure] {β φ : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (hβ : ContDiff ℝ (⊤ : ℕ∞) β) (hβc : HasCompactSupport β) (hφ : ContinuousOn φ (UJset ε))
    {g X : Matrix (Fin n) (Fin n) ℂ} (hg : g ∈ UJset ε) (hX : inG ε X) :
    HasDerivAt (fun t : ℝ => ∫ y, β (S7.toM y) *
        φ (g * NormedSpace.exp ((t : ℂ) • X) * S7.toM y) ∂ν)
      (∫ y, kerD β X (S7.toM y) * φ (g * S7.toM y) ∂ν) 0 := by
  set γ : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t => NormedSpace.exp (((-t : ℝ) : ℂ) • X) with hγ
  have hγc : Continuous γ := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_exp_neg X t).continuousAt
  have hinv : ∀ t : ℝ, γ t * γ (-t) = 1 ∧ γ (-t) * γ t = 1 := fun t => by
    constructor <;> simp only [hγ] <;> rw [← exp_add_smul] <;> simp
  have hshift : ∀ t : ℝ, ∫ y, β (S7.toM y) * φ (g * NormedSpace.exp ((t : ℂ) • X) * S7.toM y) ∂ν =
      ∫ y, β (γ t * S7.toM y) * φ (g * S7.toM y) ∂ν := by
    intro t
    obtain ⟨u, hu⟩ : γ t ∈ Set.range (fun g : S7.UJ ε => S7.toM g) := by
      rw [S7.range_toM]; exact exp_smul_mem_UJset hX (-t)
    rw [← integral_mul_left_eq_self _ u]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have e1 : S7.toM (u * y) = γ t * S7.toM y := by rw [← hu]; rfl
    have e2 : NormedSpace.exp ((t : ℂ) • X) = γ (-t) := by simp [hγ]
    simp only [e1, e2]
    rw [Matrix.mul_assoc g, ← Matrix.mul_assoc (γ (-t)), (hinv t).2, Matrix.one_mul]
  simp only [hshift]
  obtain ⟨hφc, -⟩ := integrable_ker ν hβ.continuous hβc hφ hg
  obtain ⟨hk, hkc⟩ := kerD_smooth hβ hβc X

  set Kc : Set (S7.UJ ε) := (fun y : S7.UJ ε => S7.toM y) ⁻¹'
    ((fun p : ℝ × Matrix (Fin n) (Fin n) ℂ => γ (-p.1) * p.2) ''
      (Metric.closedBall (0 : ℝ) 1 ×ˢ tsupport (kerD β X))) with hKc
  have hKcc : IsCompact Kc := (S7.isClosedEmbedding_toM ε).isCompact_preimage
    (((isCompact_closedBall _ _).prod hkc).image
      ((hγc.comp continuous_fst.neg).matrix_mul continuous_snd))
  obtain ⟨C1, hC1⟩ := hk.continuous.bounded_above_of_compact_support hkc
  obtain ⟨C2, hC2⟩ := hKcc.exists_bound_of_continuousOn hφc.continuousOn
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (𝕜 := ℝ) (x₀ := (0 : ℝ))
    (F := fun t y => β (γ t * S7.toM y) * φ (g * S7.toM y))
    (F' := fun t y => kerD β X (γ t * S7.toM y) * φ (g * S7.toM y))
    (bound := Kc.indicator fun _ => C1 * C2) (Metric.ball_mem_nhds 0 one_pos)
    (Eventually.of_forall fun t => ((hβ.continuous.comp
      (continuous_const.matrix_mul (S7.continuous_toM ε))).mul hφc).aestronglyMeasurable)
    (by simpa [hγ] using (integrable_ker ν hβ.continuous hβc hφ hg).2)
    (((hk.continuous.comp
      (continuous_const.matrix_mul (S7.continuous_toM ε))).mul hφc).aestronglyMeasurable)
    (ae_of_all _ fun y t ht => by
      by_cases hy : y ∈ Kc
      · rw [Set.indicator_of_mem hy, norm_mul]
        exact mul_le_mul (hC1 _) (hC2 y hy) (norm_nonneg _) ((norm_nonneg _).trans (hC1 0))
      · rw [Set.indicator_of_notMem hy]
        have : kerD β X (γ t * S7.toM y) = 0 := by
          by_contra h0
          refine hy ⟨(t, γ t * S7.toM y), ⟨Metric.ball_subset_closedBall ht,
            subset_tsupport _ h0⟩, ?_⟩
          simp only []
          rw [← Matrix.mul_assoc, (hinv t).2, Matrix.one_mul]
        simp [this])
    ((integrable_indicator_iff hKcc.measurableSet).mpr (integrableOn_const hKcc.measure_lt_top.ne))
    (ae_of_all _ fun y t _ => by
      have h1 := (LinearMap.toContinuousLinearMap
        (LinearMap.mulRight ℝ (S7.toM y))).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_neg X t)
      have h2 := ((hβ.differentiable (by simp)) (γ t * S7.toM y)).hasFDerivAt.comp_hasDerivAt t h1
      have h3 := h2.mul_const (φ (g * S7.toM y))
      refine HasDerivAt.congr_deriv h3 ?_
      show fderiv ℝ β (γ t * S7.toM y) (-(X * γ t) * S7.toM y) * _ = _
      rw [Matrix.neg_mul, Matrix.mul_assoc, map_neg, kerD])
  simpa [hγ] using key.2
end ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecRepro
