-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.open_RN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:12:57.34365+00:00
-- url     : https://prove2.me/submissions/48b3b18a-086a-4edf-b424-abbb57aa5001

import Definitions.hex_30.hex_52.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_DworkPowerSeriesWeights
import Definitions.hex_78.hex_6d.Def_Formalism_GaussJetBounds_GaussJetProofs_LogarithmWeightComparison
import Definitions.hex_86.hex_84.Def_Formalism_GaussJetBounds_GaussJetProofs_OrbMul
import Definitions.hex_50.hex_5e.Def_Formalism_GaussJetBounds_GaussJetProofs_OneGauss
import Definitions.hex_96.hex_ea.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffAevalLinP
import Definitions.hex_47.hex_d4.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_OneLetterJetKernel
import Theorems.hex_90.hex_31.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_iZ_apply
import Theorems.hex_69.hex_ee.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_muN_sub_RN
import Theorems.hex_fe.hex_3f.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_iZ_mem_RN
import Theorems.hex_9b.hex_0c.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_muN_finite
import Theorems.hex_df.hex_64.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_RN_sub_span
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
set_option linter.unusedVariables false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
open Formalism.MainNotions Formalism.DworkPowerSeriesWeights Formalism.IncomingBounds Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
variable (l : ℕ) [Fact l.Prime]
namespace Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
theorem _root_.solution {N : ℕ} (hN : 0 < N) :
    ∃ δ > (0 : ℝ), ∀ z ∈ RN l N, ‖z‖ < δ → ∃ r ∈ RN l N, z = (l : ℂ_[l]) * r := by
  classical
  obtain ⟨b, hbs, hbspan, hli⟩ := exists_linearIndependent ℚ_[l] (muN l N)
  let _ : Fintype b := ((muN_finite l hN).subset hbs).fintype
  let f : (b → ℚ_[l]) →ₗ[ℚ_[l]] ℂ_[l] :=
    { toFun := fun c => ∑ j, c j • (j : ℂ_[l])
      map_add' := fun c c' => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by simp [Finset.smul_sum, smul_smul] }
  have hker : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    funext j
    exact Fintype.linearIndependent_iff.mp hli c hc j
  obtain ⟨K, hK, hanti⟩ := LinearMap.exists_antilipschitzWith f hker
  refine ⟨1 / K, by positivity, fun z hz hzn => ?_⟩
  have hzb : z ∈ Submodule.span ℚ_[l] (Set.range (Subtype.val : b → ℂ_[l])) := by
    rw [Subtype.range_coe, hbspan]; exact RN_sub_span l hz
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ_[l]).mp hzb
  have hfc : f c = z := hc
  have hcn : ‖c‖ < 1 := by
    have h := hanti.le_mul_dist c 0
    rw [dist_zero_right, map_zero, dist_zero_right, hfc] at h
    calc ‖c‖ ≤ K * ‖z‖ := h
      _ < K * (1 / K) := mul_lt_mul_of_pos_left hzn (by exact_mod_cast hK)
      _ = 1 := by field_simp
  have hcj : ∀ j, ∃ u : ℤ_[l], (c j : ℚ_[l]) = (l : ℚ_[l]) * (u : ℚ_[l]) := by
    intro j
    have hj : ‖c j‖ < 1 := lt_of_le_of_lt (norm_le_pi_norm c j) hcn
    let a : ℤ_[l] := ⟨c j, hj.le⟩
    have ha : ‖a‖ < 1 := by rw [PadicInt.norm_def]; exact hj
    obtain ⟨u, hu⟩ := (PadicInt.norm_lt_one_iff_dvd a).mp ha
    refine ⟨u, ?_⟩
    have := congrArg (fun x : ℤ_[l] => (x : ℚ_[l])) hu
    simpa using this
  choose u hu using hcj
  refine ⟨∑ j, iZ l (u j) * (j : ℂ_[l]),
    sum_mem fun j _ => mul_mem (iZ_mem_RN l N _) (muN_sub_RN l N (hbs j.2)), ?_⟩
  rw [← hfc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def, hu j, map_mul, map_natCast, iZ_apply, mul_assoc]
end Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
