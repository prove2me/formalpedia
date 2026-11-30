-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.PairList.prod_claim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:27:07.022134+00:00
-- url     : https://prove2.me/submissions/366ebc35-bdc4-4f0f-b80d-1cf6c0bc25ff

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_ce.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReflectionsGenerateSubgroup
import Theorems.hex_10.hex_38.Thm_GlobalTheory_CompanionTheory_SaGen_PairList_qr_mul
import Theorems.hex_11.hex_5f.Thm_GlobalTheory_CompanionTheory_SaGen_PairList_qr_zero
import Theorems.hex_c6.hex_47.Thm_GlobalTheory_CompanionTheory_SaGen_PairList_det_qr
import Theorems.hex_0a.hex_7b.Thm_GlobalTheory_CompanionTheory_SaGen_PairList_conj_qr
import Theorems.hex_0a.hex_94.Thm_GlobalTheory_CompanionTheory_SaGen_PairList_hform_mulVec
import Theorems.hex_3d.hex_95.Thm_GlobalTheory_CompanionTheory_SaGen_PairList_tau_exists
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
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
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.PairList
open Matrix
variable {R : Type} [CommRing R] {M : ℕ}
namespace GlobalTheory.CompanionTheory.SaGen.PairList
theorem _root_.solution (c : R →+* R) (hc : ∀ x, c (c x) = x) (Jm : Matrix (Fin M) (Fin M) R)
    (hJ : ∀ i j, c (Jm j i) = Jm i j) (a₀ : Fin M → R) (n' : R)
    (hn' : n' * Formalism.UG.hform c Jm a₀ a₀ = 1) (H : Subgroup (GL (Fin M) R))
    (hH : ∀ y ∈ Formalism.UG.UJ c Jm, IsQPair c Jm (y : Matrix (Fin M) (Fin M) R) → y ∈ H)
    (l : List (GL (Fin M) R))
    (hl : ∀ y ∈ l, y ∈ Formalism.UG.UJ c Jm ∧ IsQR c Jm (y : Matrix (Fin M) (Fin M) R)) :
    ∃ h ∈ H, (h : Matrix (Fin M) (Fin M) R).det = 1 ∧ ∃ μ : R, μ * c μ = 1 ∧
      ∃ g ∈ Formalism.UG.UJ c Jm, (g : Matrix (Fin M) (Fin M) R) = qr c Jm a₀ ((μ - 1) * n') ∧ l.prod = h * g := by
  have hu : IsUnit (Formalism.UG.hform c Jm a₀ a₀) := IsUnit.of_mul_eq_one n' (by rw [mul_comm]; exact hn')
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨1, H.one_mem, by simp, 1, by simp, 1, one_mem _, ?_, by simp⟩
    simp [qr_zero]
  | append_singleton l y ih =>
    obtain ⟨h, hhH, hdet, μ, hμ, g, hgU, hg, hprod⟩ := ih (fun z hz => hl z (List.mem_append_left _ hz))
    obtain ⟨hyU, a, lam, k, ha, hlam, hk, hy⟩ := hl y (by simp)
    obtain ⟨gl, hglU, hgl, hgli⟩ := tau_exists c hc Jm hJ a₀ n' hn' lam hlam
    have hBU : g * y * gl⁻¹ * g⁻¹ ∈ Formalism.UG.UJ c Jm :=
      mul_mem (mul_mem (mul_mem hgU hyU) (inv_mem hglU)) (inv_mem hgU)
    have hBmat : ((g * y * gl⁻¹ * g⁻¹ : GL (Fin M) R) : Matrix (Fin M) (Fin M) R) =
        qr c Jm ((g : Matrix (Fin M) (Fin M) R) *ᵥ a) k *
          qr c Jm ((g : Matrix (Fin M) (Fin M) R) *ᵥ a₀) ((c lam - 1) * n') := by
      rw [← conj_qr c Jm g hgU, ← conj_qr c Jm g hgU, ← hy, ← hgli]
      have : g * y * gl⁻¹ * g⁻¹ = (g * y * g⁻¹) * (g * gl⁻¹ * g⁻¹) := by group
      rw [this]
      simp only [Units.val_mul]
    have hk' : k * Formalism.UG.hform c Jm ((g : Matrix (Fin M) (Fin M) R) *ᵥ a) ((g : Matrix (Fin M) (Fin M) R) *ᵥ a) = lam - 1 := by
      rw [hform_mulVec c Jm g hgU]; exact hk
    have hkb : (c lam - 1) * n' * Formalism.UG.hform c Jm ((g : Matrix (Fin M) (Fin M) R) *ᵥ a₀) ((g : Matrix (Fin M) (Fin M) R) *ᵥ a₀) = c lam - 1 := by
      rw [hform_mulVec c Jm g hgU]
      linear_combination (c lam - 1) * hn'
    have hBH : g * y * gl⁻¹ * g⁻¹ ∈ H := by
      refine hH _ hBU ⟨_, _, lam, k, (c lam - 1) * n', ?_, ?_, hlam, hk', hkb, hBmat⟩
      · rw [hform_mulVec c Jm g hgU]; exact ha
      · rw [hform_mulVec c Jm g hgU]; exact hu
    have hBdet : ((g * y * gl⁻¹ * g⁻¹ : GL (Fin M) R) : Matrix (Fin M) (Fin M) R).det = 1 := by
      rw [hBmat, Matrix.det_mul, det_qr, det_qr, hk', hkb]
      linear_combination hlam
    refine ⟨h * (g * y * gl⁻¹ * g⁻¹), mul_mem hhH hBH, ?_, μ * lam, ?_, g * gl, mul_mem hgU hglU, ?_, ?_⟩
    · rw [Units.val_mul, Matrix.det_mul, hdet, hBdet, one_mul]
    · rw [map_mul]
      linear_combination (lam * c lam) * hμ + hlam
    · rw [Units.val_mul, hg, hgl, qr_mul]
      congr 1
      linear_combination n' * (μ - 1) * (lam - 1) * hn'
    · rw [List.prod_append, hprod, List.prod_singleton]
      group
end GlobalTheory.CompanionTheory.SaGen.PairList
