-- Prove2me | solution 1 for GlobalTheory.RootExch.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:13:39.404134+00:00
-- url     : https://prove2.me/submissions/6d9443bf-70b2-4e7c-b99e-a86b4caec0ac

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_b9.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PatternGroupSubgroupOrderCharacterStatement
import Definitions.hex_77.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotypicTraceEqOfOneDoubleCosetStatement
import Definitions.hex_6f.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PhIUnionTrans
import Theorems.hex_19.hex_3e.Thm_GlobalTheory_RootExch_exchange
import Theorems.hex_8c.hex_a6.Thm_GlobalTheory_RootExch_phI_trans
import Theorems.hex_3a.hex_9d.Thm_GlobalTheory_RootExch_phI_free
import Theorems.hex_73.hex_31.Thm_GlobalTheory_RootExch_phI_irrefl
import Theorems.hex_c9.hex_9b.Thm_GlobalTheory_RootExch_phI_union_trans
import Theorems.hex_93.hex_13.Thm_P2M_GlobalTheory_RootExch_phI_diff__0e554d22538b
import Theorems.hex_b7.hex_90.Thm_P2M_GlobalTheory_RootExch_phI_diff__647b0ec1cf94
import Theorems.hex_07.hex_1b.Thm_P2M_GlobalTheory_RootExch_phI_conj__6d32b0accf8e
import Theorems.hex_00.hex_fe.Thm_P2M_GlobalTheory_RootExch_phI_conj__f6c139b5cdae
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
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.RootExch
variable {g : ℕ} [Fact g.Prime] {N : ℕ}
namespace GlobalTheory.RootExch
theorem _root_.solution : ∀ (g : ℕ) [Fact g.Prime] (ψ : AddChar (ZMod g) ℂ) , ψ ≠ 1 → ∀ (N k s i : ℕ), N = k + 2 * s + 1 → 1 ≤ i → i ≤ s → ∀ χ : Gn g N → ℂ, IsClass χ → tr (ePat g N (phI k s i) (eeI k s) ψ) χ = tr (ePat g N (phI k s (i - 1)) (eeI k s) ψ) χ := by
  intro g hg ψ hψ N k s i hN h1 hs χ hχ
  obtain ⟨p, hp'⟩ : ∃ p : Fin N, (p : ℕ) = i - 1 := ⟨⟨i - 1, by omega⟩, rfl⟩
  obtain ⟨q, hq'⟩ : ∃ q : Fin N, (i < s ∧ (q : ℕ) = i) ∨ (i = s ∧ (q : ℕ) = s + k) := by
    by_cases hi : i < s
    · exact ⟨⟨i, by omega⟩, Or.inl ⟨hi, rfl⟩⟩
    · exact ⟨⟨s + k, by omega⟩, Or.inr ⟨by omega, rfl⟩⟩
  have hs' : i - 1 ≤ s := by omega
  refine exchange ψ hψ (phI k s i) (phI k s (i - 1)) (eeI k s) (fun a => IsW k s a) p q ?_ ?_ ?_ ?_
    (fun a => phI_irrefl hs a) (fun a => phI_irrefl hs' a) (phI_trans hs) (phI_trans hs')
    (phI_union_trans h1 hs) (phI_free hs) (phI_free hs') (phI_diff₁ h1 hs hp') (phI_diff₂ h1 hq')
    (fun w hw => phI_conj₁ h1 hs hp' hq' w hw) (fun w hw => phI_conj₂ h1 hs hp' hq' w hw) χ hχ
  · intro a ha
    simp only [eeI, IsW] at ha
    omega
  · simp only [eeI, IsW]
    omega
  · intro ha
    simp only [IsW] at ha
    omega
  · intro ha
    simp only [IsW] at ha
    omega
end GlobalTheory.RootExch
