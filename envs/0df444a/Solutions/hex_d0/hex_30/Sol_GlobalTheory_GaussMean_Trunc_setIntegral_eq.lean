-- Prove2me | solution 1 for GlobalTheory.GaussMean.Trunc.setIntegral_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:30:49.059121+00:00
-- url     : https://prove2.me/submissions/acacccd8-8598-4192-888d-d1a4204e7d64

import Mathlib
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SiegelMeanCc
import Definitions.hex_42.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianQuadricDensityExistsPosContinuous
import Definitions.hex_ef.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsTruncatedGaussiansWithDensities
import Theorems.hex_82.hex_30.Thm_GlobalTheory_GaussMean_Trunc_sgn_mul_self
import Theorems.hex_a2.hex_3d.Thm_GlobalTheory_GaussMean_Trunc_integral_sgn
import Theorems.hex_6e.hex_be.Thm_GlobalTheory_GaussMean_Trunc_integrable_prodFun
import Theorems.hex_db.hex_94.Thm_GlobalTheory_GaussMean_Trunc_integrable_shear
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fd.hex_1f.Thm_GlobalTheory_GaussMean_Density_continuous_qEps
import Theorems.hex_f4.hex_9b.Thm_GlobalTheory_GaussMean_Density_integral_norm_sq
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean
noncomputable section
open GlobalTheory GlobalTheory.GaussMean GlobalTheory.GaussMean.Trunc
open GlobalTheory.GaussMean.Density
variable {g : ℝ → ℝ} (hc : Continuous g) (h0 : ∀ r, 0 ≤ g r) (h1 : ∀ r, g r ≤ Real.exp (-r))
include hc h0 h1
namespace GlobalTheory.GaussMean.Trunc
theorem _root_.solution {n : ℕ} (ε : Fin (n + 1) → Bool) {S : Set ℝ} (hS : MeasurableSet S) :
    ∫ y in {y | qEps ε y ∈ S}, prodFun g y = ∫ t in S, dens g ε t := by
  set ε' : Fin n → Bool := fun i => ε ((0 : Fin (n + 1)).succAbove i) with hε'
  have hm : MeasurableSet {y : Fin (n + 1) → ℂ | qEps ε y ∈ S} := (continuous_qEps ε).measurable hS
  have hp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0).symm
  have hi := (integrable_prodFun hc h0 h1 (n + 1)).indicator hm
  have hi' := (hp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hi
  have hs : Integrable (Function.uncurry fun (y : Fin n → ℂ) (t : ℝ) =>
      prodFun g y * (Set.Ioi (0 : ℝ)).indicator g (sgn ℝ (ε 0) * (t - qEps ε' y)))
      (volume.prod (volume.restrict S)) := by
    have := (integrable_shear hc h0 h1 ε' (ε 0)).integrableOn (s := Set.univ ×ˢ S)
    rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at this
  rw [← integral_indicator hm, ← hp.integral_comp']
  refine (integral_prod_symm _ hi').trans ?_
  unfold dens
  rw [integral_const_mul, ← integral_integral_swap hs, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have e1 := integral_norm_sq fun r => S.indicator (fun _ => prodFun g y * g r) (sgn ℝ (ε 0) * r + qEps ε' y)
  have e2 := integral_sgn (ε 0) (qEps ε' y) ((Set.Ioi (0 : ℝ)).indicator
    fun r => S.indicator (fun _ => prodFun g y * g r) (sgn ℝ (ε 0) * r + qEps ε' y))
  rw [← integral_indicator measurableSet_Ioi, ← e2] at e1
  beta_reduce
  rw [← integral_indicator hS]
  refine Eq.trans ?_ (e1.trans ?_)
  · refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    set w := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0).symm (z, y) with hw
    have a1 : qEps ε w = sgn ℝ (ε 0) * ‖z‖ ^ 2 + qEps ε' y := by
      simp only [hw, qEps, Fin.sum_univ_succAbove _ (0 : Fin (n + 1)), hε',
        MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_apply_same,
        Fin.insertNth_apply_succAbove, sgn]
    have a2 : prodFun g w = prodFun g y * g (‖z‖ ^ 2) := by
      simp only [hw, prodFun, Fin.prod_univ_succAbove _ (0 : Fin (n + 1)),
        MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_apply_same,
        Fin.insertNth_apply_succAbove]
      rw [mul_comm]
    show Set.indicator _ _ w = _
    beta_reduce
    rw [← a1, ← a2]
    rfl
  · congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have a : sgn ℝ (ε 0) * (sgn ℝ (ε 0) * (t - qEps ε' y)) + qEps ε' y = t := by
      rw [← mul_assoc, sgn_mul_self]; ring
    by_cases b1 : sgn ℝ (ε 0) * (t - qEps ε' y) ∈ Set.Ioi (0 : ℝ) <;> by_cases b2 : t ∈ S <;>
      simp only [Set.indicator_of_mem, Set.indicator_of_notMem, a, b1, b2, not_false_eq_true, mul_zero]
end GlobalTheory.GaussMean.Trunc
