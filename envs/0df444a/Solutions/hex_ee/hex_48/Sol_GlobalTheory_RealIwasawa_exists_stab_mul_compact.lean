-- Prove2me | solution 1 for GlobalTheory.RealIwasawa.exists_stab_mul_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:09:22.3032+00:00
-- url     : https://prove2.me/submissions/97fe39f3-25d6-4610-a3ae-a49e0aef1d42

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_bb.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsUnitaryCommMulEqOfGram
import Definitions.hex_56.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompositionUnitaryIsotropicFlag
import Theorems.hex_fa.hex_75.Thm_GlobalTheory_RealIwasawa_exists_unitary_flag
import Theorems.hex_68.hex_83.Thm_GlobalTheory_RealIwasawa_exists_proj
import Theorems.hex_be.hex_85.Thm_GlobalTheory_RealIwasawa_finrank_map_toLin
import Theorems.hex_5e.hex_3c.Thm_GlobalTheory_RealIwasawa_proj_mul_eq
import Theorems.hex_96.hex_48.Thm_GlobalTheory_RealIwasawa_exists_uMat
import Theorems.hex_ef.hex_5c.Thm_GlobalTheory_RealIwasawa_uMat_mul
import Theorems.hex_94.hex_5b.Thm_GlobalTheory_RealIwasawa_uMat_inv_mul
import Theorems.hex_40.hex_a5.Thm_GlobalTheory_RealIwasawa_uMat_mul_inv
import Theorems.hex_6e.hex_dc.Thm_GlobalTheory_RealIwasawa_uMat_form
import Theorems.hex_2d.hex_e9.Thm_GlobalTheory_RealIwasawa_proj_iso
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6b.hex_8c.Thm_Formalism_REAL_Jm_conjTranspose
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
import Theorems.hex_52.hex_ca.Thm_GlobalTheory_HCXi_exists_unitary_comm_mul_eq_of_gram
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
open Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.RealIwasawa
open Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
variable {n : ℕ}
variable {ε : Fin n → Bool}
variable {a : ℕ} {j : Fin a → ℕ} {W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ)}
namespace GlobalTheory.RealIwasawa
theorem _root_.solution (hW : IsIsoFlag ε j W) (g : Formalism.REAL.UJ ε) :
    ∃ k ∈ maxK ε, ∀ i, ∀ y ∈ W i, uMat (g * k⁻¹) *ᵥ y ∈ W i := by
  let c : ℕ → Fin (a + 1) := fun i => ⟨min i a, by omega⟩
  have hc : Monotone c := fun i k h => Fin.mk_le_mk.2 (by omega)
  have hci : ∀ i : Fin (a + 1), c i = i := fun i => Fin.ext (by simp only [c]; omega)
  obtain ⟨U, hU, hUW⟩ := exists_unitary_flag (fun i => W (c i)) (fun i => (W (c i)).map (Matrix.toLin' (uMat g⁻¹)))
    (by simpa [c] using hW.1) (hW.2.1.comp hc) (fun i k h => Submodule.map_mono (hW.2.1 (hc h)))
    (fun i => (finrank_map_toLin _ _ (uMat_mul_inv g) _).symm) a
  have hgU : ∀ i, ∀ y ∈ W i, (uMat g * U) *ᵥ y ∈ W i := fun i y hy => by
    obtain ⟨z, hz, hz'⟩ := hUW i (by omega) y (by rw [hci]; exact hy)
    rw [← Matrix.mulVec_mulVec, ← hz', Matrix.toLin'_apply, Matrix.mulVec_mulVec, uMat_mul_inv, Matrix.one_mulVec]
    rw [hci] at hz; exact hz
  obtain ⟨T, hT0, hT1, hT2⟩ := exists_proj (W (Fin.last a))
  have hiso := proj_iso hW hT0 hT1
  have e := proj_mul_eq hT1 hT2 (hgU (Fin.last a))
  obtain ⟨V, hV1, hV2, hV3⟩ := GlobalTheory.HCXi.exists_unitary_comm_mul_eq_of_gram (Formalism.REAL.Jm ε)
    (Formalism.REAL.Jm_conjTranspose ε) (Formalism.REAL.Jm_mul_self ε) T (U * T)
    (by rw [conjTranspose_mul, mul_assoc, ← mul_assoc Uᴴ, hU, one_mul]) (by
      have : (U * T)ᴴ * Formalism.REAL.Jm ε * (U * T) =
          (uMat g * U * T)ᴴ * Formalism.REAL.Jm ε * (uMat g * U * T) := by
        conv_lhs => rw [← uMat_form g]
        simp only [conjTranspose_mul, mul_assoc]
      rw [this, ← e, hT0, hiso, mul_assoc T _ T, conjTranspose_mul, hT0, mul_assoc, mul_assoc, ← mul_assoc T,
        ← mul_assoc _ T, hiso]
      simp)
  obtain ⟨k, hk, -⟩ := exists_uMat (ε := ε) V (by rw [mul_assoc, ← hV2, ← mul_assoc, hV1, one_mul])
  refine ⟨k⁻¹, ?_, fun i y hy => ?_⟩
  · have h1 : uMat k⁻¹ = Vᴴ := by
      have := uMat_inv_mul k
      rw [hk] at this
      rw [← mul_one (uMat k⁻¹), ← mul_eq_one_comm.1 hV1, ← mul_assoc, this, one_mul]
    show _ = _
    rw [h1, conjTranspose_conjTranspose, mul_eq_one_comm.1 hV1]
  · have hy' := hT2 y (hW.2.1 (Fin.le_last i) hy)
    have := hgU i y hy
    rw [inv_inv, uMat_mul, hk, ← hy', Matrix.mulVec_mulVec, mul_assoc, hV3, ← mul_assoc, ← Matrix.mulVec_mulVec, hy']
    exact this
end GlobalTheory.RealIwasawa
