-- Prove2me | solution 1 for GlobalTheory.FlagBasis.Cong.col_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:11:40.508459+00:00
-- url     : https://prove2.me/submissions/42b02829-9b1e-4c69-9796-37af0d8a8a6d

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_30.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelCongruenceIffFlagConditions
import Theorems.hex_ba.hex_7d.Thm_GlobalTheory_FlagBasis_Cong_inv_mulVec_col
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
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV GlobalTheory.FlagBasis
open scoped TensorProduct
open GlobalTheory GlobalTheory.FlagBasis GlobalTheory.FlagBasis.Cong
variable {A : Type} [CommRing A] {S : Subring A} {n : ℕ} {g : A}
namespace GlobalTheory.FlagBasis.Cong
theorem _root_.solution (B C m X : Matrix (Fin n) (Fin n) A) (hCB : C * B = 1) (hX : X * B = B * m) (hBC : B * C = 1)
    (hm : ∀ i j, m i j ∈ S) (M : Submodule S (Fin n → A))
    (hM : ∀ y, y ∈ M ↔ ∀ i, ∃ t ∈ S, (C *ᵥ y) i = g * t)
    (T : Set (Fin n → A)) (N : ℕ) (ε : A) (j : Fin n) (v : Fin n → A) (hv : (ε • fun l => B l j) - v ∈ M)
    (h1 : ∀ s ∈ T, ∃ (u : A) (i : Fin n), i.val < N ∧ (u • fun l => B l i) - s ∈ M)
    (h2 : ∀ i : Fin n, i.val < N → (ε • fun l => B l i) ∈ Submodule.span S T ⊔ M) :
    X *ᵥ v ∈ Submodule.span S T ⊔ M ↔ ∀ i : Fin n, N ≤ i.val → ∃ t ∈ S, ε * m i j = g * t := by
  have hCX : C * X = m * C := by
    calc C * X = C * X * (B * C) := by rw [hBC, mul_one]
      _ = C * (X * B) * C := by simp only [mul_assoc]
      _ = m * C := by rw [hX, ← mul_assoc, hCB, one_mul]
  have hXM : ∀ y ∈ M, X *ᵥ y ∈ M := by
    intro y hy
    rw [hM] at hy ⊢
    choose t ht ht' using hy
    intro i
    refine ⟨∑ l, m i l * t l, sum_mem fun l _ => mul_mem (hm i l) (ht l), ?_⟩
    rw [Matrix.mulVec_mulVec, hCX, ← Matrix.mulVec_mulVec, Finset.mul_sum]
    show ∑ l, m i l * (C *ᵥ y) l = _
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ht' l]; ring
  have hsum : X *ᵥ (ε • fun l => B l j) = ∑ i, m i j • (ε • fun l => B l i) := by
    ext l
    have : (X *ᵥ fun l => B l j) l = (X * B) l j := rfl
    rw [Matrix.mulVec_smul, Pi.smul_apply, this, hX, Matrix.mul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hd : X *ᵥ (ε • fun l => B l j) - X *ᵥ v ∈ M := by
    rw [← Matrix.mulVec_sub]; exact hXM _ hv
  have hred : X *ᵥ v ∈ Submodule.span S T ⊔ M ↔ X *ᵥ (ε • fun l => B l j) ∈ Submodule.span S T ⊔ M := by
    have hd' : X *ᵥ (ε • fun l => B l j) - X *ᵥ v ∈ Submodule.span S T ⊔ M := Submodule.mem_sup_right hd
    constructor
    · intro h; simpa using add_mem hd' h
    · intro h; simpa using sub_mem h hd'
  rw [hred]
  constructor
  · intro h i hi
    let Q : Submodule S (Fin n → A) :=
      { carrier := {y | ∃ t ∈ S, (C *ᵥ y) i = g * t}
        add_mem' := by
          rintro a b ⟨s, hs, ha⟩ ⟨t, ht, hb⟩
          exact ⟨s + t, add_mem hs ht, by rw [Matrix.mulVec_add, Pi.add_apply, ha, hb]; ring⟩
        zero_mem' := ⟨0, zero_mem _, by simp⟩
        smul_mem' := by
          rintro c a ⟨s, hs, ha⟩
          refine ⟨c * s, mul_mem c.2 hs, ?_⟩
          show (C *ᵥ ((c : A) • a)) i = _
          rw [Matrix.mulVec_smul, Pi.smul_apply, ha, smul_eq_mul]; ring }
    have hMQ : M ≤ Q := fun y hy => (hM y).1 hy i
    have hTQ : Submodule.span S T ≤ Q := by
      refine Submodule.span_le.2 fun s hs => ?_
      obtain ⟨u, i', hi', hu⟩ := h1 s hs
      have h0 : (u • fun l => B l i') ∈ Q := by
        refine ⟨0, zero_mem _, ?_⟩
        rw [inv_mulVec_col B C hCB, if_neg, mul_zero]
        rintro rfl; omega
      simpa using sub_mem h0 (hMQ hu)
    obtain ⟨t, ht, h'⟩ := sup_le hTQ hMQ h
    refine ⟨t, ht, ?_⟩
    rw [← h', Matrix.mulVec_mulVec, hCX, ← Matrix.mulVec_mulVec]
    show _ = ∑ l, m i l * (C *ᵥ (ε • fun l => B l j)) l
    simp only [inv_mulVec_col B C hCB, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  · intro h
    rw [hsum]
    refine sum_mem fun i _ => ?_
    by_cases hi : i.val < N
    · exact Submodule.smul_mem _ (⟨m i j, hm i j⟩ : S) (h2 i hi)
    · obtain ⟨t, ht, h'⟩ := h i (not_lt.1 hi)
      refine Submodule.mem_sup_right ((hM _).2 fun l => ?_)
      rw [smul_smul, inv_mulVec_col B C hCB]
      split_ifs
      · exact ⟨t, ht, by rw [← h', mul_comm]⟩
      · exact ⟨0, zero_mem _, by simp⟩
end GlobalTheory.FlagBasis.Cong
