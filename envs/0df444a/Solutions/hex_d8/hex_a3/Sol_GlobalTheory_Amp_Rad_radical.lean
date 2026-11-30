-- Prove2me | solution 1 for GlobalTheory.Amp.Rad.radical
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:11:02.4767+00:00
-- url     : https://prove2.me/submissions/42636b8d-89bb-4a29-bcb4-e78ef785bccd

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Theorems.hex_74.hex_0e.Thm_GlobalTheory_Amp_Rad_cases3
import Theorems.hex_2c.hex_24.Thm_GlobalTheory_Amp_Rad_eI_inj
import Theorems.hex_3d.hex_d3.Thm_GlobalTheory_Amp_Rad_wI_inj
import Theorems.hex_c4.hex_78.Thm_GlobalTheory_Amp_Rad_esI_inj
import Theorems.hex_81.hex_8f.Thm_GlobalTheory_Amp_Rad_eI_ne_wI
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_Amp_Rad_eI_ne_esI
import Theorems.hex_a2.hex_0c.Thm_GlobalTheory_Amp_Rad_wI_ne_esI
import Theorems.hex_c0.hex_d3.Thm_GlobalTheory_Amp_Rad_wI_ne_eI
import Theorems.hex_2e.hex_37.Thm_GlobalTheory_Amp_Rad_esI_ne_eI
import Theorems.hex_ce.hex_b8.Thm_GlobalTheory_Amp_Rad_esI_ne_wI
import Theorems.hex_e3.hex_d2.Thm_GlobalTheory_Amp_Rad_herm_bvec
import Theorems.hex_5c.hex_20.Thm_GlobalTheory_Amp_Rad_pEl_ee
import Theorems.hex_71.hex_e0.Thm_GlobalTheory_Amp_Rad_pEl_ew
import Theorems.hex_10.hex_c7.Thm_GlobalTheory_Amp_Rad_pEl_es
import Theorems.hex_0a.hex_b0.Thm_GlobalTheory_Amp_Rad_pEl_we
import Theorems.hex_69.hex_1f.Thm_GlobalTheory_Amp_Rad_pEl_ww
import Theorems.hex_7c.hex_7d.Thm_GlobalTheory_Amp_Rad_pEl_ws
import Theorems.hex_00.hex_a5.Thm_GlobalTheory_Amp_Rad_pEl_se
import Theorems.hex_bf.hex_0d.Thm_GlobalTheory_Amp_Rad_pEl_sw
import Theorems.hex_b4.hex_a3.Thm_GlobalTheory_Amp_Rad_pEl_ss
import Theorems.hex_13.hex_48.Thm_GlobalTheory_Amp_Rad_pEl_mul
import Theorems.hex_89.hex_20.Thm_GlobalTheory_Amp_Rad_pEl_inv
import Theorems.hex_b9.hex_28.Thm_GlobalTheory_Amp_Rad_pEl_mem_UH
import Theorems.hex_22.hex_70.Thm_GlobalTheory_Amp_Rad_mEmb_mem
import Theorems.hex_f3.hex_a7.Thm_GlobalTheory_Amp_Rad_mEmb_inv
import Theorems.hex_74.hex_08.Thm_GlobalTheory_Amp_Rad_skewM_skew
import Theorems.hex_45.hex_01.Thm_GlobalTheory_Amp_Rad_skewM_unique
import Theorems.hex_df.hex_0b.Thm_GlobalTheory_Amp_Rad_mulVec_bvec
import Theorems.hex_04.hex_a8.Thm_GlobalTheory_Amp_Rad_bvec_apply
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
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.Rad
variable {k r : ℕ}
namespace GlobalTheory.Amp.Rad
theorem _root_.solution : ∀ k r : ℕ, (∀ (B : Fin r → Fin (k + 1) → ℂ) (S : Matrix (Fin r) (Fin r) ℂ), (∀ a : Fin r, pEl k r B S *ᵥ bvec (eI k r a) = bvec (eI k r a)) ∧ (∀ j : Fin (k + 1), pEl k r B S *ᵥ bvec (wI k r j) = bvec (wI k r j) - ∑ b, herm (Hb k) (bvec j) (B b) • bvec (eI k r b)) ∧ (∀ b : Fin r, pEl k r B S *ᵥ bvec (esI k r b) = bvec (esI k r b) + (∑ j, B b j • bvec (wI k r j)) + ∑ a, (S a b - herm (Hb k) (B b) (B a) / 2) • bvec (eI k r a)) ∧ (Sᴴ = -S → pEl k r B S ∈ Nset k r ∧ (pEl k r B S)⁻¹ = pEl k r (-B) (-S))) ∧ (∀ (s : UT r → ℂ) (t : Fin r → ℝ), (skewM s t)ᴴ = -skewM s t) ∧ (∀ S : Matrix (Fin r) (Fin r) ℂ, Sᴴ = -S → ∃! p : (UT r → ℂ) × (Fin r → ℝ), S = skewM p.1 p.2) ∧ (∀ B B' (S S' : Matrix (Fin r) (Fin r) ℂ), pEl k r B S * pEl k r B' S' = pEl k r (B + B') (S + S' + Matrix.of fun a b => (herm (Hb k) (B b) (B' a) - herm (Hb k) (B' b) (B a)) / 2)) ∧ ∀ m ∈ UH (Hb k), mEmb k r m ∈ GG k r ∧ (mEmb k r m)⁻¹ = mEmb k r m⁻¹ := by
  intro k r
  refine ⟨fun B S => ⟨fun a => ?_, fun j => ?_, fun b => ?_, fun hS => ⟨⟨pEl_mem_UH B S hS, ?_, ?_⟩, pEl_inv B S⟩⟩,
    skewM_skew, skewM_unique, pEl_mul, fun m hm => ⟨mEmb_mem m hm, mEmb_inv m hm⟩⟩
  · funext x
    rw [mulVec_bvec, bvec_apply]
    induction x using cases3 <;> simp [pEl_ee, pEl_we, pEl_se, eI_inj, wI_ne_eI, esI_ne_eI]
  · funext x
    rw [mulVec_bvec]
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, bvec_apply, herm_bvec]
    induction x using cases3 <;>
      simp [pEl_ew, pEl_ww, pEl_sw, eI_inj, wI_inj, wI_ne_eI, esI_ne_eI, eI_ne_wI, esI_ne_wI]
  · funext x
    rw [mulVec_bvec]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, bvec_apply]
    induction x using cases3 <;>
      simp [pEl_es, pEl_ws, pEl_ss, eI_inj, wI_inj, esI_inj, wI_ne_eI, esI_ne_eI, eI_ne_wI, esI_ne_wI,
        eI_ne_esI, wI_ne_esI]
  · intro a x _
    induction x using cases3 <;> simp [pEl_ee, pEl_we, pEl_se, eI_inj, wI_ne_eI, esI_ne_eI]
  · intro x y h1 h2 h3
    induction x using cases3 with
    | h1 a => exact absurd a.2 (by simp only [eI] at h3; omega)
    | h2 i =>
      induction y using cases3 with
      | h1 a => exact absurd a.2 (by simp only [eI] at h1; omega)
      | h2 j => simp [pEl_ww, wI_inj]
      | h3 a => exact absurd a.2 (by simp only [esI] at h2; omega)
    | h3 b =>
      induction y using cases3 with
      | h1 a => exact absurd a.2 (by simp only [eI] at h1; omega)
      | h2 j => simp [pEl_sw, esI_ne_wI]
      | h3 a => exact absurd a.2 (by simp only [esI] at h2; omega)
end GlobalTheory.Amp.Rad
