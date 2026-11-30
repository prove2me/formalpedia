-- Prove2me | solution 1 for GlobalTheory.GelfValSym.tot_swap_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:02:46.916442+00:00
-- url     : https://prove2.me/submissions/2e197f0f-2132-40db-8b9d-20edd58c7cae

import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_be.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfandValuesShift
import Theorems.hex_ff.hex_c8.Thm_GlobalTheory_GelfValSym_tot_eq
import Theorems.hex_08.hex_34.Thm_GlobalTheory_GelfValSym_amat_swap_semiconj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.GelfValSym
namespace GlobalTheory.GelfValSym
theorem _root_.solution {n : ℕ} (l : Fin n → ℂ) (p q : Fin n) (hpq : q.val = p.val + 1)
    (hd : l p - l q - 1 ≠ 0) (k : ℕ) :
    ∑ a, ∑ b, (Formalism.REAL.Amat (l ∘ Equiv.swap p q) ^ k) a b = ∑ a, ∑ b, (Formalism.REAL.Amat l ^ k) a b := by
  set t : ℂ := (l p - l q) / (l p - l q - 1) with ht_def
  have ht : t * (l p - l q - 1) = l p - l q := by rw [ht_def]; field_simp
  set w : Fin n → ℂ := Pi.single p 1 - Pi.single q 1 with hw
  have hne : p ≠ q := by intro h; rw [h] at hpq; omega
  have hsum : ∑ c, w c = 0 := by simp [hw, Finset.sum_sub_distrib]
  set Q : Matrix (Fin n) (Fin n) ℂ := 1 - t • vecMulVec w w with hQ_def
  have hQ : SemiconjBy Q (Formalism.REAL.Amat l) (Formalism.REAL.Amat (l ∘ Equiv.swap p q)) :=
    amat_swap_semiconj l p q hpq t ht
  have hk := hQ.pow_right k
  have hl : (fun _ => (1 : ℂ)) ᵥ* Q = fun _ => 1 := by
    funext b
    simp only [hQ_def, vecMul_sub, vecMul_one, vecMul_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have : ((fun _ => (1 : ℂ)) ᵥ* vecMulVec w w) b = 0 := by
      simp [vecMul, dotProduct, vecMulVec_apply, ← Finset.sum_mul, hsum]
    rw [this, mul_zero, sub_zero]
  have hr : Q *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
    funext a
    simp only [hQ_def, sub_mulVec, one_mulVec, Pi.sub_apply]
    have : ((t • vecMulVec w w) *ᵥ (fun _ => (1 : ℂ))) a = 0 := by
      simp [mulVec, dotProduct, vecMulVec_apply, ← Finset.mul_sum, hsum]
    rw [this, sub_zero]
  rw [tot_eq, tot_eq]
  calc (fun _ => (1 : ℂ)) ⬝ᵥ (Formalism.REAL.Amat (l ∘ Equiv.swap p q) ^ k *ᵥ fun _ => 1)
      = (fun _ => (1 : ℂ)) ⬝ᵥ (Formalism.REAL.Amat (l ∘ Equiv.swap p q) ^ k *ᵥ (Q *ᵥ fun _ => 1)) := by rw [hr]
    _ = (fun _ => (1 : ℂ)) ⬝ᵥ ((Formalism.REAL.Amat (l ∘ Equiv.swap p q) ^ k * Q) *ᵥ fun _ => 1) := by
        rw [mulVec_mulVec]
    _ = (fun _ => (1 : ℂ)) ⬝ᵥ ((Q * Formalism.REAL.Amat l ^ k) *ᵥ fun _ => 1) := by rw [hk.eq]
    _ = (fun _ => (1 : ℂ)) ⬝ᵥ (Q *ᵥ (Formalism.REAL.Amat l ^ k *ᵥ fun _ => 1)) := by rw [mulVec_mulVec]
    _ = ((fun _ => (1 : ℂ)) ᵥ* Q) ⬝ᵥ (Formalism.REAL.Amat l ^ k *ᵥ fun _ => 1) := dotProduct_mulVec _ _ _
    _ = _ := by rw [hl]
end GlobalTheory.GelfValSym
