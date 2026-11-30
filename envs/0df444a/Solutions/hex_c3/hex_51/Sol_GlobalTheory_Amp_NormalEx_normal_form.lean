-- Prove2me | solution 1 for GlobalTheory.Amp.NormalEx.normal_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:33:49.545899+00:00
-- url     : https://prove2.me/submissions/6f1add7c-6126-4b1b-af0a-901151da0168

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_d5.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRadicalNormalFormPairOfFlags
import Theorems.hex_04.hex_d7.Thm_GlobalTheory_Amp_NormalEx_point_facts
import Theorems.hex_54.hex_7a.Thm_GlobalTheory_Amp_NormalEx_herm_eI
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_Amp_NormalEx_eI_herm
import Theorems.hex_98.hex_3f.Thm_GlobalTheory_Amp_NormalEx_herm_isom
import Theorems.hex_ad.hex_79.Thm_GlobalTheory_Amp_NormalEx_isUnit_det
import Theorems.hex_b6.hex_e3.Thm_GlobalTheory_Amp_NormalEx_mul_mem
import Theorems.hex_9b.hex_b1.Thm_P2M_GlobalTheory_Amp_NormalEx_graph__c32c79e31eac
import Theorems.hex_fc.hex_0d.Thm_GlobalTheory_Amp_NormalEx_pEl_eI
import Theorems.hex_f3.hex_a4.Thm_GlobalTheory_Amp_NormalEx_Zr_left
import Theorems.hex_b9.hex_98.Thm_GlobalTheory_Amp_NormalEx_Zr_right
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_04.hex_a8.Thm_GlobalTheory_Amp_Rad_bvec_apply
import Theorems.hex_2e.hex_37.Thm_GlobalTheory_Amp_Rad_esI_ne_eI
import Theorems.hex_df.hex_0b.Thm_GlobalTheory_Amp_Rad_mulVec_bvec
import Theorems.hex_89.hex_20.Thm_GlobalTheory_Amp_Rad_pEl_inv
import Theorems.hex_b9.hex_28.Thm_GlobalTheory_Amp_Rad_pEl_mem_UH
import Theorems.hex_74.hex_08.Thm_GlobalTheory_Amp_Rad_skewM_skew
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
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.Amp.Rad
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.NormalEx
variable {k r : ℕ}
namespace GlobalTheory.Amp.NormalEx
theorem _root_.solution : ∀ (k r : ℕ) (z z' : (Fin (2 * r + k + 1) → ℂ)) (g₀ : Mat k r) (p : Point ℂ (r + 1)), TwoFl k r z z' g₀ → ZhatO k r z z' g₀ = ptMat p → ∃ p₁ p₀ : PPar k r, pOf k r p₀ *ᵥ z' = z' ∧ IsNormal k r (fun a => blockIdx p.1 a.val) (pOf k r p₁ * g₀ * (pOf k r p₀)⁻¹) ∧ Zr k r (pOf k r p₁ * g₀ * (pOf k r p₀)⁻¹) = Zr k r g₀ ∧ ∀ a : Fin r, blockIdx p.1 a.val ≠ blockIdx p.1 r := by
  intro k r z z' g p ⟨_, hz', _, _, hg, _, hD⟩ hp
  have hu := isUnit_det hg
  have hf : ∀ (y : Fin (2 * r + k + 1) → ℂ) (a : Fin r), fvec k r y a.castSucc = bvec (eI k r a) := fun y a => by
    simp [fvec]
  have hfl : fvec k r z' (Fin.last r) = z' := by simp [fvec]
  have hZ : ∀ a b : Fin r, Formalism.QuantumDeterminants.Zhat k r z z' g a.castSucc b.castSucc = Zr k r g a b := fun a b => by
    simp only [Formalism.QuantumDeterminants.Zhat, hf, herm_eI, mulVec_bvec, Zr]
  have hdet : (Zr k r g).det ≠ 0 := by
    intro h
    apply hD
    unfold Dr Dmin
    rw [norm_eq_zero, ← h]
    congr 1
    ext a b
    exact hZ a b
  have hn : ∀ a b : Fin (r + 1), ‖Formalism.QuantumDeterminants.Zhat k r z z' g a b‖ = ‖ptEntry p.1 a.val b.val‖ := fun a b => by
    have := congrArg norm (congrFun (congrFun hp a) b)
    simpa [ZhatO, ptMat] using this
  obtain ⟨hB, hlast, h0⟩ := point_facts p (Zr k r g) hdet fun a b => by
    rw [← hZ, hn]; rfl
  have hgi : ∀ v, g *ᵥ (g⁻¹ *ᵥ v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have hee : ∀ a b : Fin r, herm (Hpk k r) (bvec (eI k r a)) (bvec (eI k r b)) = 0 := fun a b => by
    rw [herm_eI, bvec_apply, if_neg (esI_ne_eI _ _)]
  obtain ⟨q₁, h1, -⟩ := graph' (fun b => g *ᵥ bvec (eI k r b)) (fun a b => by rw [herm_isom hg, hee])
    (Zr k r g) hdet (fun a b => mulVec_bvec _ _ _)
  obtain ⟨q₀, h2, h3⟩ := graph' (fun b => g⁻¹ *ᵥ bvec (eI k r b))
    (fun a b => by rw [← herm_isom hg, hgi, hgi, hee]) (Zr k r g)ᴴ
    (by rw [Matrix.det_conjTranspose]; exact star_ne_zero.2 hdet) (fun a b => by
      refine (herm_eI _ a).symm.trans ?_
      rw [← herm_isom hg, hgi, eI_herm, mulVec_bvec]; rfl)
  have hZe : Zr k r (pOf k r q₁ * g * (pOf k r q₀)⁻¹) = Zr k r g := by
    unfold pOf
    rw [pEl_inv, Zr_right, Zr_left]
  have m₁ : pOf k r q₁ ∈ GG k r := pEl_mem_UH _ _ (skewM_skew _ _)
  have m₀ : pOf k r q₀ ∈ GG k r := pEl_mem_UH _ _ (skewM_skew _ _)
  have m₀' : (pOf k r q₀)⁻¹ ∈ GG k r := by
    unfold pOf
    rw [pEl_inv]
    exact pEl_mem_UH _ _ (by rw [Matrix.conjTranspose_neg, skewM_skew])
  have hfix : ∀ (q : PPar k r) (a : Fin r), (pOf k r q)⁻¹ *ᵥ bvec (eI k r a) = bvec (eI k r a) := fun q a => by
    unfold pOf
    rw [pEl_inv, pEl_eI]
  refine ⟨q₁, q₀, h3 z' hz' fun b => ?_, ⟨mul_mem (mul_mem m₁ hg) m₀', fun a => ⟨?_, ?_⟩, by rw [hZe]; exact hB⟩,
    hZe, hlast⟩
  · have := hn b.castSucc (Fin.last r)
    simp only [Fin.val_castSucc, Fin.val_last, h0, norm_zero, norm_eq_zero, Formalism.QuantumDeterminants.Zhat, hf, hfl] at this
    rw [← herm_isom hg, hgi, this]
  · rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ (isUnit_det m₀),
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hfix]
    exact h2 a
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hfix]
    exact h1 a
end GlobalTheory.Amp.NormalEx
