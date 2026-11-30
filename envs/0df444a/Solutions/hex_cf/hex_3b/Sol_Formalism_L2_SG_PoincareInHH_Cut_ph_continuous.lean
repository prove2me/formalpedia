-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.ph_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:11:58.831339+00:00
-- url     : https://prove2.me/submissions/e6b2f765-e437-4001-a179-7b97508bfe3c

import Mathlib
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Theorems.hex_e3.hex_3f.Thm_Formalism_L2_SG_PoincareInHH_Cut_level_subgroup_isClopen
import Theorems.hex_d9.hex_d2.Thm_Formalism_L2_SG_PoincareInHH_Cut_level_character_eq_conj_idempotent
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_4e.hex_64.Thm_Formalism_L2_SG_PoincareInHH_Cut_evL_apply
import Theorems.hex_46.hex_01.Thm_Formalism_L2_SG_PoincareInHH_Cut_ph_eq
import Theorems.hex_c0.hex_72.Thm_Formalism_L2_SG_PoincareInHH_Cut_ph_eq_zero
import Theorems.hex_06.hex_d2.Thm_Formalism_L2_SG_PoincareInHH_Cut_ph_right_K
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.PoincareInHH.Cut
theorem _root_.solution (hK : X.LevelSubgroupCharacter) (hKL : X.LevelSubgroupNormalized) (hWD : PhWellDef X u hK) (T : Cu X u hK) :
    Continuous (Ph X u hK T) := by
  rw [continuous_iff_continuousAt]
  intro y
  have hKo : IsOpen X.K2 := (level_subgroup_isClopen X hK hKL).isOpen
  set N : Set X.B.I.GA := {y' | y.2⁻¹ * y'.2 ∈ X.K2} with hNdef
  have hNo : IsOpen N := hKo.preimage (continuous_const.mul continuous_snd)
  have hyN : y ∈ N := by
    show y.2⁻¹ * y.2 ∈ X.K2
    rw [inv_mul_cancel]; exact hK.1
  have hsplit : ∀ y' : X.B.I.GA, y' = ((y'.1, y.2) : X.B.I.GA) * (1, y.2⁻¹ * y'.2) := fun y' => by
    ext <;> simp
  by_cases hex : ∃ n h k, IsDec X u y.2 n h k
  · obtain ⟨n, h, k, hd⟩ := hex
    set v : ℂ := ((X.B.μf X.K2).toReal : ℂ)
    let G : X.B.I.GA → ℂ := fun y' => (star (X.B.e (y.2⁻¹ * y'.2)) * v) *
      (X.psiFinU u n * X.chi2 k * evL X u hK T h (X.Wu u y'.1))
    have hG : Continuous G := by
      have he : Continuous X.B.e := (X.B.e_adm.1).continuous
      exact ((continuous_star.comp (he.comp (continuous_const.mul continuous_snd))).mul continuous_const).mul
        (continuous_const.mul ((evL X u hK T h).continuous.comp ((X.Wu_spec u).2.2.1.comp continuous_fst)))
    have heq : ∀ y' ∈ N, G y' = Ph X u hK T y' := by
      intro y' hy'
      have hy'' : y.2⁻¹ * y'.2 ∈ X.K2 := hy'
      rw [hsplit y', ph_right_K X u hK hWD T _ _ hy'', level_character_eq_conj_idempotent X hKL _ hy'']
      have hd' : IsDec X u ((y'.1, y.2) : X.B.I.GA).2 n h k := hd
      rw [ph_eq X u hK hWD T _ n h k hd']
      simp only [G, phVal, evL_apply]
      have e1 : (((y'.1, y.2) : X.B.I.GA) * (1, y.2⁻¹ * y'.2)).2 = y'.2 := by simp
      have e2 : (((y'.1, y.2) : X.B.I.GA) * (1, y.2⁻¹ * y'.2)).1 = y'.1 := by simp
      rw [e1, e2]
    exact hG.continuousAt.congr (Filter.eventuallyEq_of_mem (hNo.mem_nhds hyN) heq)
  · have h0 : ∀ y' ∈ N, (fun _ => (0 : ℂ)) y' = Ph X u hK T y' := by
      intro y' hy'
      have hy'' : y.2⁻¹ * y'.2 ∈ X.K2 := hy'
      refine (ph_eq_zero X u hK T _ ?_).symm
      rintro ⟨n, h, k, hn, hk, hy2⟩
      refine hex ⟨n, h, k * (y.2⁻¹ * y'.2)⁻¹, hn, hK.2.1 _ hk _ (hK.2.2.1 _ hy''), ?_⟩
      rw [show y.2 = y'.2 * (y.2⁻¹ * y'.2)⁻¹ by group, hy2]
      group
    exact continuousAt_const.congr (Filter.eventuallyEq_of_mem (hNo.mem_nhds hyN) h0)
end Formalism.L2.SG.PoincareInHH.Cut
