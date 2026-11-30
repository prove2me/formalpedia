-- Prove2me | solution 1 for GlobalTheory.FinGL.GGFree.perm_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:58:29.563347+00:00
-- url     : https://prove2.me/submissions/f805d093-67fb-4333-a5b4-e07f7f99d08a

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
import Definitions.hex_75.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerSpaceDimFiniteGLLeOne
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.GGFree
open GlobalTheory.FinGL Formalism.L2.DIV Module
namespace GlobalTheory.FinGL.GGFree
theorem _root_.solution {n : ℕ} {T : Type} (w : Equiv.Perm (Fin n)) (t : Fin n → T)
    (h : ∀ a b : Fin n, a < b → w a < w b →
      ((w b).val = (w a).val + 1 ↔ b.val = a.val + 1) ∧ (b.val = a.val + 1 → t a = t b)) (c : Fin n) :
    w (w c).rev = c.rev ∧ t (w c).rev = t c := by
  let f : Equiv.Perm (Fin n) := w.trans Fin.revPerm
  have hf : ∀ i, f i = (w i).rev := fun _ => rfl
  have mono : ∀ p : Equiv.Perm (Fin n),
      (∀ a b : Fin n, b.val = a.val + 1 → (p b).val < (p a).val → (p a).val = (p b).val + 1) →
      Monotone fun i : Fin n => i.val + (p i).val := by
    intro p hp
    cases n with
    | zero => intro a; exact a.elim0
    | succ m =>
      refine Fin.monotone_iff_le_succ.2 fun i => ?_
      have := hp i.castSucc i.succ (by simp)
      simp only [Fin.val_succ, Fin.val_castSucc] at this ⊢
      omega
  have m1 := mono f (fun a b hab hlt => by
    have ha := (w a).2
    have hb := (w b).2
    simp only [hf, Fin.val_rev] at hlt ⊢
    have := (h a b (by show a.val < b.val; omega) (by show (w a).val < (w b).val; omega)).1.2 hab
    omega)
  have m2 := mono f.symm (fun a b hab hlt => by
    have ea : (w (f.symm a)).rev = a := by rw [← hf]; simp
    have eb : (w (f.symm b)).rev = b := by rw [← hf]; simp
    have ea' := congrArg Fin.val ea
    have eb' := congrArg Fin.val eb
    have ha := (w (f.symm a)).2
    have hb := (w (f.symm b)).2
    simp only [Fin.val_rev] at ea' eb'
    exact (h (f.symm b) (f.symm a) hlt (by show (w (f.symm b)).val < (w (f.symm a)).val; omega)).1.1 (by omega))
  have e1 : (fun i : Fin n => i.val + (f.symm i).val) ∘ f = fun i : Fin n => i.val + (f i).val := by
    funext i; simp [add_comm]
  have e2 := Tuple.unique_monotone (f := fun i : Fin n => i.val + (f.symm i).val) (σ := f) (τ := 1)
    (by rw [e1]; exact m1) (by simpa using m2)
  rw [e1] at e2
  have e3 : ∀ i, f i = f.symm i := fun i => by
    have := congrFun e2 i
    simp at this
    exact Fin.ext this
  have e4 : ∀ i, f (f i) = i := fun i => by rw [e3 (f i)]; simp
  have ht : ∀ k : ℕ, ∀ a b : Fin n, b.val = a.val + k → a.val + (f a).val = b.val + (f b).val → t a = t b := by
    intro k
    induction k with
    | zero => intro a b hab _; rw [show a = b from Fin.ext (by omega)]
    | succ k ih =>
      intro a b hab hs
      let a' : Fin n := ⟨a.val + 1, by have := b.2; omega⟩
      have ha' : a'.val = a.val + 1 := rfl
      have l1 : a.val + (f a).val ≤ a'.val + (f a').val := m1 (show a.val ≤ a'.val by omega)
      have l2 : a'.val + (f a').val ≤ b.val + (f b).val := m1 (show a'.val ≤ b.val by omega)
      rw [← ih a' b (by omega) (by omega)]
      have hlt : (f a').val < (f a).val := by omega
      have h1 := (w a).2
      have h2 := (w a').2
      simp only [hf, Fin.val_rev] at hlt
      exact (h a a' (by show a.val < a'.val; omega) (by show (w a).val < (w a').val; omega)).2 ha'
  refine ⟨?_, ?_⟩
  · have := e4 c
    rw [hf, hf] at this
    exact Fin.rev_eq_iff.1 this
  · rw [← hf]
    rcases le_total c.val (f c).val with hc | hc
    · exact (ht ((f c).val - c.val) c (f c) (by omega) (by rw [e4]; omega)).symm
    · exact ht (c.val - (f c).val) (f c) c (by omega) (by rw [e4]; omega)
end GlobalTheory.FinGL.GGFree
