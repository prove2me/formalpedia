-- Prove2me | solution 1 for GlobalTheory.LvT.LevModel.infinite_PP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:48:58.125427+00:00
-- url     : https://prove2.me/submissions/d8884866-cc15-4260-90d8-e0dfcc7345ec

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_c5.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_InfiniteGroup
import Theorems.hex_db.hex_9c.Thm_GlobalTheory_LvT_LevModel_q_inv_not_mem
import Theorems.hex_56.hex_aa.Thm_GlobalTheory_LvT_LevModel_dq_inv_mv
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


section
noncomputable section
namespace GlobalTheory.LvT.LevModel
open Formalism.BasicNotions Classical
section Pairs
variable {q : ℕ} {F : Type} [Field F] {Lc : LocF q F} {n : ℕ}
private lemma iter_mvO_dq_inv_apply (a : Fin n) (k : ℕ) (y : Fin n → Lc.K) (b : Fin n) :
    (⇑(mvO (dq Lc a)⁻¹))^[k] y b = if b = a then (q : Lc.K) ^ k * y b else y b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', dq_inv_mv, ih]
    split_ifs <;> ring
private lemma mem_iter_actPP_stdPair_iff (a : Fin n) (k : ℕ) (y : Fin n → Lc.K) :
    y ∈ ((actPP (dq Lc a))^[k] (stdPair Lc a)).1.L ↔ (⇑(mvO (dq Lc a)⁻¹))^[k] y ∈ Lc.std n := by
  induction k generalizing y with
  | zero => exact Iff.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply' (actPP (dq Lc a)), Function.iterate_succ_apply]
    exact ih _
end Pairs
variable {D : D7} {u : D.what₂.Word}
end GlobalTheory.LvT.LevModel
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.LevModel
open Formalism.BasicNotions Classical
variable {q : ℕ} {F : Type} [Field F] {Lc : LocF q F} {n : ℕ}
namespace GlobalTheory.LvT.LevModel
theorem _root_.solution (Lc : LocF q F) (a : Fin n) : Infinite (LocF.PP Lc n) := by
  have hq : (q : Lc.K) ≠ 0 := Lc.q_ne
  have hqO : (q : Lc.K) ∈ Lc.O := natCast_mem Lc.O q
  have key : ∀ j k, (((q : Lc.K))⁻¹ ^ k • (Pi.single a 1 : Fin n → Lc.K)) ∈
      ((actPP (dq Lc a))^[j] (stdPair Lc a)).1.L ↔ (q : Lc.K) ^ j * ((q : Lc.K))⁻¹ ^ k ∈ Lc.O := by
    intro j k
    rw [mem_iter_actPP_stdPair_iff, mem_std]
    simp only [iter_mvO_dq_inv_apply]
    constructor
    · intro h
      simpa using h a
    · intro h b
      by_cases hb : b = a
      · subst hb
        simpa using h
      · simp [hb]
  have hA : ∀ k, (((q : Lc.K))⁻¹ ^ k • (Pi.single a 1 : Fin n → Lc.K)) ∈
      ((actPP (dq Lc a))^[k] (stdPair Lc a)).1.L := fun k => by
    rw [key, ← mul_pow, mul_inv_cancel₀ hq, one_pow]
    exact Lc.O.one_mem
  have hpow : ∀ m, ((q : Lc.K))⁻¹ ^ (m + 1) ∉ Lc.O := fun m hm => q_inv_not_mem Lc (by
    have h2 : ((q : Lc.K))⁻¹ ^ (m + 1) * (q : Lc.K) ^ m = ((q : Lc.K))⁻¹ := by
      rw [pow_succ, mul_comm (((q : Lc.K))⁻¹ ^ m), mul_assoc, ← mul_pow, inv_mul_cancel₀ hq,
        one_pow, mul_one]
    rw [← h2]
    exact Lc.O.mul_mem hm (Lc.O.pow_mem hqO m))
  have hB : ∀ j m, (((q : Lc.K))⁻¹ ^ (j + m + 1) • (Pi.single a 1 : Fin n → Lc.K)) ∉
      ((actPP (dq Lc a))^[j] (stdPair Lc a)).1.L := fun j m h => by
    rw [key, show j + m + 1 = j + (m + 1) by omega, pow_add, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hq, one_pow, one_mul] at h
    exact hpow m h
  refine Infinite.of_injective (fun k : ℕ => (actPP (dq Lc a))^[k] (stdPair Lc a)) ?_
  intro j k hjk
  have hjk' : (actPP (dq Lc a))^[j] (stdPair Lc a) = (actPP (dq Lc a))^[k] (stdPair Lc a) := hjk
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have h3 := hA (j + m + 1)
    rw [← hjk'] at h3
    exact hB j m h3
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have h3 := hA (k + m + 1)
    rw [hjk'] at h3
    exact hB k m h3
end GlobalTheory.LvT.LevModel
