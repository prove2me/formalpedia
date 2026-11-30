-- Prove2me | solution 1 for GlobalTheory.GLm.TraceTail.card_uniUp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:33:16.207+00:00
-- url     : https://prove2.me/submissions/11a08392-cf8d-4310-ac97-6ec51aba88e2

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_63.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsUnitOfIsUniUp
import Theorems.hex_d3.hex_65.Thm_GlobalTheory_GLm_TraceTail_isUnit_of_isUniUp
import Theorems.hex_f1.hex_63.Thm_GlobalTheory_GLm_TraceTail_val_toG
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
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.TraceTail
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLm.TraceTail
theorem _root_.solution (N : ℕ) (S : ℕ → Prop) :
    (Finset.univ.filter fun u : Gn g N => IsUniUp (u : Mt g N) ∧
      ∀ b, S b → ∀ a, a < b → entN (u : Mt g N) a b = 0).card =
      g ^ (∑ b ∈ Finset.range N, if S b then 0 else b) := by
  let T : Fin N → Fin N → Finset (ZMod g) := fun a b =>
    if a < b ∧ ¬ S b then Finset.univ else {(1 : Mt g N) a b}
  have key : ∀ M : Mt g N, (IsUniUp M ∧ ∀ b, S b → ∀ a, a < b → entN M a b = 0) ↔
      ∀ a b, M a b ∈ T a b := by
    intro M
    simp only [T]
    constructor
    · rintro ⟨h1, h2⟩ a b
      split_ifs with h
      · simp
      · rw [Finset.mem_singleton]
        rcases lt_trichotomy a b with hab | hab | hab
        · have hS : S b := by tauto
          have := h2 b hS a hab
          simp only [entN, a.2, b.2, and_self, dif_pos] at this
          rw [Matrix.one_apply_ne hab.ne]; exact this
        · subst hab; rw [(h1 a a).2 rfl, Matrix.one_apply_eq]
        · rw [(h1 a b).1 hab, Matrix.one_apply_ne hab.ne']
    · intro h
      refine ⟨fun a b => ⟨fun hab => ?_, fun hab => ?_⟩, fun b hb a hab => ?_⟩
      · have := h a b
        rw [if_neg (fun h' => lt_asymm hab h'.1), Finset.mem_singleton] at this
        rw [this, Matrix.one_apply_ne hab.ne']
      · subst hab
        have := h a a
        rw [if_neg (fun h' => lt_irrefl _ h'.1), Finset.mem_singleton] at this
        rw [this, Matrix.one_apply_eq]
      · unfold entN
        split_ifs with hN
        · have := h ⟨a, hN.1⟩ ⟨b, hN.2⟩
          rw [if_neg (fun h' => h'.2 hb), Finset.mem_singleton] at this
          rw [this, Matrix.one_apply_ne (by intro h'; simp at h'; omega)]
        · rfl
  have h1 : (Finset.univ.filter fun u : Gn g N => IsUniUp (u : Mt g N) ∧
      ∀ b, S b → ∀ a, a < b → entN (u : Mt g N) a b = 0).card =
      (Fintype.piFinset fun a => Fintype.piFinset fun b => T a b).card := by
    refine Finset.card_bij (fun u _ => (u : Mt g N)) (fun u hu => ?_) (fun u _ v _ h => Units.ext h)
      (fun M hM => ?_)
    · exact Fintype.mem_piFinset.2 fun a => Fintype.mem_piFinset.2 fun b =>
        (key _).1 (Finset.mem_filter.1 hu).2 a b
    · have := (key M).2 fun a b => Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 hM a) b
      have hu := isUnit_of_isUniUp this.1
      refine ⟨toG M, ?_, val_toG hu⟩
      rw [Finset.mem_filter, val_toG hu]
      exact ⟨Finset.mem_univ _, this⟩
  rw [h1, Fintype.card_piFinset]
  simp only [Fintype.card_piFinset]
  rw [Finset.prod_comm, ← Finset.prod_pow_eq_pow_sum, Finset.prod_range]
  refine Finset.prod_congr rfl fun b _ => ?_
  by_cases hb : S b
  · simp [T, hb]
  · have : ∀ a, (T a b).card = if a < b then g else 1 := by
      intro a
      by_cases hab : a < b <;> simp [T, hb, hab]
    simp only [this, hb, if_false]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 1
    rw [show Finset.univ.filter (fun a => a < b) = Finset.Iio b by ext; simp]
    simp
end GlobalTheory.GLm.TraceTail
