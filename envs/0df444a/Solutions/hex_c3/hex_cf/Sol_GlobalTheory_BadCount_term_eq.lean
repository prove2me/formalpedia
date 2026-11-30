-- Prove2me | solution 1 for GlobalTheory.BadCount.term_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:49:16.220207+00:00
-- url     : https://prove2.me/submissions/23f6495a-28a1-43a2-89b7-19284e54b456

import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_66.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankRangeMulLeftIdempotentGroupAlgebra
import Definitions.hex_ec.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriSubOnePow
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_ba.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffOneRealOfIdem
import Theorems.hex_ec.hex_2c.Thm_GlobalTheory_BadCount_coeff_lvlIdem_eq
import Theorems.hex_50.hex_04.Thm_GlobalTheory_BadCount_isUniUp_one
import Theorems.hex_b3.hex_ba.Thm_GlobalTheory_BadCount_sd_one
import Theorems.hex_f6.hex_69.Thm_GlobalTheory_BadCount_coeff_badElt
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_cd.hex_21.Thm_GlobalTheory_RowLev_Red_map_inv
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders GlobalTheory.BadCount Module
noncomputable section
open GlobalTheory GlobalTheory.BadCount
open Polynomial
variable (D : D7)
open Classical
namespace GlobalTheory.BadCount
theorem _root_.solution [Fintype (G0g D.nd)] (P : Subgroup (G0g D.nd)) (lam : P →* ℂˣ)
    (ψ : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), AddChar (ZMod (D.host.g kv.1)) ℂ) (hW : IsWhit D P lam ψ)
    (k : Fin 2) (S : Finset (Tup D k)) (y : G0g D.nd) :
    (Formalism.L2.DIV.lvlIdem P lam).coeff y * (badElt D k S).coeff (y⁻¹ * 1) =
      if ∀ kv : (Σ k : Fin 2, D.nd.PlG k), kv.1 ≠ k → y kv = 1 then
        (Nat.card P : ℂ)⁻¹ * ∑ t ∈ S, ∏ v : D.nd.PlG k, phiAt D k (ψ ⟨k, v⟩) (t v) (y ⟨k, v⟩) else 0 := by
  have hTi : (∀ kv : (Σ k : Fin 2, D.nd.PlG k), kv.1 ≠ k → (y⁻¹ * 1) kv = 1) ↔
      (∀ kv : (Σ k : Fin 2, D.nd.PlG k), kv.1 ≠ k → y kv = 1) := by
    simp only [mul_one, Pi.inv_apply, inv_eq_one]
  rw [coeff_badElt]
  by_cases hT : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), kv.1 ≠ k → y kv = 1
  · rw [if_pos hT, if_pos (hTi.2 hT), coeff_lvlIdem_eq]
    split_ifs with hP
    · have hu : ∀ v : D.nd.PlG k, IsUniUp ((y ⟨k, v⟩ : GL (Fin D.R.r) (ZMod (D.host.g k))) :
          Matrix (Fin D.R.r) (Fin D.R.r) (ZMod (D.host.g k))) := fun v => (hW.2.1 y).1 hP ⟨k, v⟩
      have hlam : ((lam (⟨y, hP⟩ : P)⁻¹ : ℂˣ) : ℂ) =
          ∏ v : D.nd.PlG k, (ψ ⟨k, v⟩ (sdg ((y ⟨k, v⟩ : GL (Fin D.R.r) (ZMod (D.host.g k))) :
            Matrix (Fin D.R.r) (Fin D.R.r) (ZMod (D.host.g k)))))⁻¹ := by
        rw [map_inv, Units.val_inv_eq_inv_val, hW.2.2, ← Finset.prod_inv_distrib, Fintype.prod_sigma,
          Fintype.prod_eq_single k]
        intro k' hk'
        refine Finset.prod_eq_one fun v _ => ?_
        have e1 : ((⟨y, hP⟩ : P) : G0g D.nd) ⟨k', v⟩ = 1 := hT ⟨k', v⟩ hk'
        rw [e1, Units.val_one, sd_one, AddChar.map_zero_eq_one, inv_one]
      rw [hlam, mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [phiAt, if_pos (hu v)]
      simp only [mul_one, Pi.inv_apply]
    · rw [zero_mul]
      obtain ⟨v, hv⟩ : ∃ v : D.nd.PlG k, ¬ IsUniUp ((y ⟨k, v⟩ : GL (Fin D.R.r) (ZMod (D.host.g k))) :
          Matrix (Fin D.R.r) (Fin D.R.r) (ZMod (D.host.g k))) := by
        by_contra hc
        push_neg at hc
        apply hP
        rw [hW.2.1]
        rintro ⟨k', v⟩
        by_cases h : k' = k
        · subst h
          exact hc v
        · rw [hT ⟨k', v⟩ h, Units.val_one]
          exact isUniUp_one
      refine (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun t _ => ?_)).symm
      refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
      rw [phiAt, if_neg hv]
  · rw [if_neg hT, if_neg (fun h => hT (hTi.1 h)), mul_zero]
end GlobalTheory.BadCount
