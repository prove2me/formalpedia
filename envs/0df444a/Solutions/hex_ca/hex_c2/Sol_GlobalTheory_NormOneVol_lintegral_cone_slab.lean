-- Prove2me | solution 1 for GlobalTheory.NormOneVol.lintegral_cone_slab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:13:21.286153+00:00
-- url     : https://prove2.me/submissions/fd31806e-97bd-47d4-a34e-0121c4c62a6b

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_68.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlNormOneAdelicQuotientVolumeOneEqResidue
import Theorems.hex_59.hex_1d.Thm_GlobalTheory_NormOneVol_volume_cone_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.NormOneVol
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open scoped Classical
namespace GlobalTheory.NormOneVol
theorem _root_.solution (K : Type) [Field K] [NumberField K] :
    ∫⁻ x in fundamentalCone K ∩ {x | 1 ≤ mixedEmbedding.norm x ∧ mixedEmbedding.norm x < Real.exp 1},
      ENNReal.ofReal (mixedEmbedding.norm x)⁻¹ = volume (normLeOne K) := by
  have hN : Measurable (fun x : mixedSpace K => mixedEmbedding.norm x) :=
    (mixedEmbedding.continuous_norm K).measurable
  have hV : volume (normLeOne K) ≠ ⊤ := by
    rw [volume_normLeOne]; finiteness
  set e := Real.exp 1 with he
  have he1 : 1 < e := Real.one_lt_exp_iff.2 one_pos
  set S := fundamentalCone K ∩ {x | mixedEmbedding.norm x ≤ e} with hS
  have hSm : MeasurableSet S := (measurableSet_fundamentalCone K).inter (measurableSet_le hN measurable_const)
  have : IsFiniteMeasure (volume.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ, hS, volume_cone_le]
    exact ENNReal.mul_lt_top hV.lt_top ENNReal.ofReal_lt_top⟩
  have hmap : (volume.restrict S).map (fun x : mixedSpace K => mixedEmbedding.norm x) =
      volume (normLeOne K) • volume.restrict (Set.Ioc 0 e) := by
    refine Measure.ext_of_Iic _ _ fun t => ?_
    rw [Measure.map_apply hN measurableSet_Iic, Measure.restrict_apply' hSm, Measure.smul_apply,
      Measure.restrict_apply measurableSet_Iic, smul_eq_mul]
    have e1 : (fun x : mixedSpace K => mixedEmbedding.norm x) ⁻¹' Set.Iic t ∩ S =
        fundamentalCone K ∩ {x | mixedEmbedding.norm x ≤ min t e} := by
      ext x; simp [hS]; tauto
    have e2 : Set.Iic t ∩ Set.Ioc 0 e = Set.Ioc 0 (min t e) := by
      ext x; simp; tauto
    rw [e1, e2, volume_cone_le, Real.volume_Ioc, sub_zero]
  have e3 : fundamentalCone K ∩ {x | 1 ≤ mixedEmbedding.norm x ∧ mixedEmbedding.norm x < e} =
      (fun x : mixedSpace K => mixedEmbedding.norm x) ⁻¹' Set.Ico 1 e ∩ S := by
    ext x
    simp only [hS, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico, Set.mem_setOf_eq]
    exact ⟨fun h => ⟨h.2, h.1, h.2.2.le⟩, fun h => ⟨h.2.1, h.1⟩⟩
  rw [e3, ← Measure.restrict_restrict (hN measurableSet_Ico),
    ← setLIntegral_map (f := fun t : ℝ => ENNReal.ofReal t⁻¹) measurableSet_Ico (by fun_prop) hN, hmap,
    Measure.restrict_smul, lintegral_smul_measure, Measure.restrict_restrict measurableSet_Ico]
  have e4 : Set.Ico 1 e ∩ Set.Ioc 0 e = Set.Ico 1 e :=
    Set.inter_eq_left.2 fun x hx => ⟨by linarith [hx.1], hx.2.le⟩
  have hint : IntervalIntegrable (fun t : ℝ => t⁻¹) volume 1 e :=
    intervalIntegral.intervalIntegrable_inv (f := id) (fun x hx => by
      rw [Set.uIcc_of_le he1.le] at hx; exact (by linarith [hx.1] : 0 < x).ne') continuousOn_id
  rw [e4, Measure.restrict_congr_set Ico_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hint.1, ← intervalIntegral.integral_of_le he1.le,
    integral_inv_of_pos one_pos (by linarith), div_one, he, Real.log_exp]
  · simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact inv_nonneg.2 (by linarith [hx.1])
end GlobalTheory.NormOneVol
