-- Prove2me | solution 1 for PI.WBL.Cv.piAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:49:50.139492+00:00
-- url     : https://prove2.me/submissions/63b4a59e-c76e-4316-9dbb-7ce883b5ed09

import Definitions.hex_40.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_SfiniteMuN
import Definitions.hex_b8.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvGrp
import Definitions.hex_6d.hex_d0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvPi
import Theorems.hex_33.hex_08.Thm_PI_WBL_Cv_blockW_in
import Theorems.hex_ed.hex_9c.Thm_PI_WBL_Cv_blockW_in_out
import Theorems.hex_0f.hex_8b.Thm_PI_WBL_Cv_blockW_out
import Theorems.hex_7e.hex_c0.Thm_PI_WBL_Cv_blockW_mul
import Theorems.hex_d4.hex_5f.Thm_PI_WBL_Cv_eq_blockW
import Theorems.hex_0b.hex_d0.Thm_PI_WBL_Cv_ub_unitary
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_9b.hex_06.Thm_PI_WBL_Cv_uh_inv
import Theorems.hex_d4.hex_f9.Thm_PI_WBL_Cv_uh_mul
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


section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
namespace PI.WBL.Cv
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions PI.BesselLine PI.WBL
section PiRep
variable {k r : ℕ}
private theorem ub_conj_mem_UJset_and_eq_blockW {z : Fin (2 * r + k + 1) → ℂ} {g : Mx k r} (hT : 0 < Tz k r z)
    (hg : IsFrameW k r z g) {a : Mx k r} (ha : a ∈ UWset k r z) :
    ub (g⁻¹ * a * g) ∈ UJset (allPos k) ∧ a = g * blockW k r (ub (g⁻¹ * a * g)) * g⁻¹ := by
  obtain ⟨hgU, hgfix, hgz⟩ := hg
  obtain ⟨haU, hafix, haz⟩ := ha
  obtain ⟨hg1, hg2, hgi⟩ := uh_inv hgU
  obtain ⟨c, hc_def⟩ : ∃ c, c = g⁻¹ * a * g := ⟨_, rfl⟩
  rw [← hc_def]
  have hcU : c ∈ UH (Hpk k r) := by
    rw [hc_def]
    exact uh_mul (uh_mul hgi haU) hgU
  have hinvfix : ∀ v, g *ᵥ v = v → g⁻¹ *ᵥ v = v := by
    intro v hv
    calc g⁻¹ *ᵥ v = g⁻¹ *ᵥ (g *ᵥ v) := by rw [hv]
      _ = v := by rw [Matrix.mulVec_mulVec, hg2, Matrix.one_mulVec]
  have hfixc : ∀ v, g *ᵥ v = v → a *ᵥ v = v → c *ᵥ v = v := by
    intro v hv hav
    rw [hc_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv, hav, hinvfix v hv]
  have hw : c *ᵥ bvec (wI k r (Fin.last k)) = bvec (wI k r (Fin.last k)) := by
    have hT' : ((Real.sqrt (Tz k r z) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hT).ne'
    have hz' : g⁻¹ *ᵥ z = ((Real.sqrt (Tz k r z) : ℝ) : ℂ) • bvec (wI k r (Fin.last k)) := by
      calc g⁻¹ *ᵥ z = g⁻¹ *ᵥ (g *ᵥ (((Real.sqrt (Tz k r z) : ℝ) : ℂ) • bvec (wI k r (Fin.last k)))) := by
            rw [hgz]
        _ = _ := by rw [Matrix.mulVec_mulVec, hg2, Matrix.one_mulVec]
    have h1 : c *ᵥ (((Real.sqrt (Tz k r z) : ℝ) : ℂ) • bvec (wI k r (Fin.last k))) =
        ((Real.sqrt (Tz k r z) : ℝ) : ℂ) • bvec (wI k r (Fin.last k)) := by
      rw [hc_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hgz, haz, hz']
    rw [Matrix.mulVec_smul] at h1
    exact smul_right_injective _ hT' h1
  have hfixall : ∀ l, ¬ inB k r l → c *ᵥ bvec l = bvec l := by
    intro l hl
    unfold inB at hl
    have hll := l.isLt
    by_cases h1 : l.val < r
    · have := hfixc _ (hgfix ⟨l.val, h1⟩).1 (hafix ⟨l.val, h1⟩).1
      have e : eI k r ⟨l.val, h1⟩ = l := Fin.ext rfl
      rwa [e] at this
    · by_cases h2 : l.val = r + k
      · have e : wI k r (Fin.last k) = l := Fin.ext (by simp [wI]; omega)
        rw [← e]
        exact hw
      · have h3 : 2 * r + k - l.val < r := by omega
        have := hfixc _ (hgfix ⟨2 * r + k - l.val, h3⟩).2 (hafix ⟨2 * r + k - l.val, h3⟩).2
        have e : esI k r ⟨2 * r + k - l.val, h3⟩ = l := Fin.ext (by simp [esI]; omega)
        rwa [e] at this
  have hb := eq_blockW hcU hfixall
  refine ⟨ub_unitary hcU hb, ?_⟩
  calc a = g * c * g⁻¹ := by
        rw [hc_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hg1, Matrix.one_mul, Matrix.mul_assoc, hg1,
          Matrix.mul_one]
    _ = g * blockW k r (ub c) * g⁻¹ := by rw [← hb]
end PiRep
end PI.WBL.Cv
end
end

set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open PI PI.WBL PI.WBL.Cv
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions PI.BesselLine PI.WBL
variable {k r : ℕ}
namespace PI.WBL.Cv
theorem _root_.solution : PiAll := by
  intro k r z u Wp _ _ π hz hT hπ
  obtain ⟨g, hg, hH⟩ := hπ
  obtain ⟨_, _, ⟨⟨h1, hmul⟩, hiso, _⟩, _⟩ := hH
  obtain ⟨hg1, hg2, _⟩ := uh_inv hg.1
  have hb1 : blockW k r (1 : Matrix (Fin k) (Fin k) ℂ) = 1 := by
    ext i j
    rw [Matrix.one_apply]
    by_cases hi : inB k r i
    · by_cases hj : inB k r j
      · rw [blockW_in hi hj, Matrix.one_apply]
        unfold inB at hi hj
        simp only [Fin.ext_iff, Fin.val_mk]
        split_ifs <;> first | rfl | (exfalso; omega)
      · rw [blockW_in_out hi hj, if_neg (by rintro rfl; exact hj hi)]
    · rw [blockW_out hi]
  refine ⟨?_, ?_, ?_⟩
  · have e := h1
    simp only [hb1, Matrix.mul_one, hg1] at e
    exact e
  · intro a ha b hb
    obtain ⟨hua, hea⟩ := ub_conj_mem_UJset_and_eq_blockW hT hg ha
    obtain ⟨hub, heb⟩ := ub_conj_mem_UJset_and_eq_blockW hT hg hb
    have hab : a * b = g * blockW k r (ub (g⁻¹ * a * g) * ub (g⁻¹ * b * g)) * g⁻¹ := by
      rw [blockW_mul]
      conv_lhs => rw [hea, heb]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc g⁻¹ g, hg2, Matrix.one_mul]
    have e := hmul _ hua _ hub
    simp only at e
    rw [hab, e, ← hea, ← heb]
  · intro a ha x
    obtain ⟨hua, hea⟩ := ub_conj_mem_UJset_and_eq_blockW hT hg ha
    rw [hea]
    exact hiso _ hua x
end PI.WBL.Cv
