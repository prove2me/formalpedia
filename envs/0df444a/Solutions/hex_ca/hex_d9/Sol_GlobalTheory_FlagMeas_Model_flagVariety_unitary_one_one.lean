-- Prove2me | solution 1 for GlobalTheory.FlagMeas.Model.flagVariety_unitary_one_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:57:26.785383+00:00
-- url     : https://prove2.me/submissions/09e8cfbc-c4d8-4f3e-86a4-0bb4cfbf8ac9

import Mathlib
import Definitions.hex_84.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DefClassNum
import Definitions.hex_27.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsIsotropicFlagUnitaryOneOne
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
open MeasureTheory NumberField Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.FlagMeas GlobalTheory.FlagMeas.Model
open Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
namespace GlobalTheory.FlagMeas.Model
theorem _root_.solution : flagN e2 W2 = Set.range nU := by
  ext g
  constructor
  · rintro ⟨h1, -⟩
    have h := h1 0 ![1, 1] (Submodule.subset_span rfl)
    change _ ∈ (⊥ : Submodule ℂ (Fin 2 → ℂ)) at h
    rw [Submodule.mem_bot, sub_eq_zero] at h
    have hu : (uMat g)ᴴ * Formalism.REAL.Jm e2 * uMat g = Formalism.REAL.Jm e2 := g.2
    have a0 := congrFun h 0
    have a1 := congrFun h 1
    have b00 := congrFun (congrFun hu 0) 0
    have b01 := congrFun (congrFun hu 0) 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at a0 a1
    simp [Formalism.REAL.Jm, e2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal] at b00 b01
    set a := uMat g 0 0 with ha
    set b := uMat g 0 1 with hb
    set c := uMat g 1 0 with hc
    set d := uMat g 1 1 with hd
    have hb' : b = 1 - a := by linear_combination a0
    have hd' : d = 1 - c := by linear_combination a1
    have hac : (starRingEnd ℂ) a - (starRingEnd ℂ) c = 1 := by
      rw [hb', hd'] at b01
      linear_combination b00 + b01
    have hac' : a = 1 + c := by
      have := congrArg (starRingEnd ℂ) hac
      simp at this
      linear_combination this
    have hre : c.re = 0 := by
      have h3 : c + (starRingEnd ℂ) c = 0 := by
        have h4 : (starRingEnd ℂ) a = 1 + (starRingEnd ℂ) c := by linear_combination hac
        rw [h4, hac'] at b00
        linear_combination b00
      have := congrArg Complex.re h3
      simp at this
      linarith
    have hcI : c = ((2 * c.im : ℝ) : ℂ) * Complex.I / 2 := by
      apply Complex.ext <;> simp [hre]
    refine ⟨2 * c.im, Subtype.ext (Units.ext ?_)⟩
    change nM (2 * c.im) = uMat g
    ext i j
    fin_cases i <;> fin_cases j
    · change 1 + _ = a
      rw [← hcI, hac']
    · change -_ = b
      rw [← hcI, hb', hac']; ring
    · change _ = c
      exact hcI.symm
    · change 1 - _ = d
      rw [← hcI, hd']
  · rintro ⟨t, rfl⟩
    have key : ∀ a : ℂ, uMat (nU t) *ᵥ (a • ![1, 1]) - a • ![1, 1] = 0 := by
      intro a
      change nM t *ᵥ (a • ![1, 1]) - a • ![1, 1] = 0
      ext i
      fin_cases i <;> simp [nM, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
    refine ⟨fun i y hy => ?_, fun y hy => ?_⟩
    · fin_cases i
      change y ∈ Submodule.span ℂ {![1, 1]} at hy
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
      rw [key]; exact Submodule.zero_mem _
    · have h := hy ![1, 1] (Submodule.subset_span rfl)
      simp [Formalism.REAL.Jm, e2, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.diagonal] at h
      have : y = y 0 • ![1, 1] := by
        ext i
        fin_cases i
        · simp
        · simp; linear_combination -h
      rw [this, key]; exact Submodule.zero_mem _
end GlobalTheory.FlagMeas.Model
