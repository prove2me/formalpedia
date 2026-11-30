-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcX.IntWittAlg.algWitt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:12:23.10474+00:00
-- url     : https://prove2.me/submissions/e4764ba3-4663-4c0f-8ca7-ba241abf3a8e

import Mathlib
import Definitions.hex_cc.hex_87.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXIntWittAlg
import Definitions.hex_6b.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_TopoGram
import Definitions.hex_41.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_AlgWittAlt
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_8c.hex_7c.Thm_Formalism_L2_SG_Pf_NcX_IntWittAlg_cT_mem
import Theorems.hex_da.hex_de.Thm_Formalism_L2_SG_Pf_NcX_IntWittAlg_hform_add_left
import Theorems.hex_9a.hex_35.Thm_Formalism_L2_SG_Pf_NcX_IntWittAlg_hform_add_right
import Theorems.hex_2a.hex_e0.Thm_Formalism_L2_SG_Pf_NcX_IntWittAlg_hform_conj
import Theorems.hex_f7.hex_61.Thm_Formalism_L2_SG_Pf_NcX_IntWittAlg_hform_mem
import Theorems.hex_35.hex_ea.Thm_Formalism_L2_SG_Pf_NcX_IntWittAlg_hform_smul_left
import Theorems.hex_72.hex_e1.Thm_Formalism_L2_SG_Pf_NcX_IntWittAlg_hform_smul_right
import Theorems.hex_19.hex_7d.Thm_Formalism_L2_SG_Pf_NcX_IntWittAlg_hform_sub_left
import Theorems.hex_ec.hex_a3.Thm_Formalism_L2_SG_Pf_NcX_IntWittAlg_hform_sub_right
import Theorems.hex_ac.hex_5b.Thm_Formalism_L2_SG_Pf_NcX_IntWittAlg_hform_sum_left
import Theorems.hex_2b.hex_36.Thm_Formalism_L2_SG_Pf_NcX_IntWittAlg_hform_sum_right
import Theorems.hex_bf.hex_f8.Thm_Formalism_L2_SG_Pf_NcX_IntWittAlg_mulVec_mem
import Theorems.hex_72.hex_ff.Thm_Formalism_L2_SG_Pf_NcX_IntWittAlg_pM_mem
import Theorems.hex_15.hex_d2.Thm_Formalism_L2_SG_Pf_NcX_IntWittAlg_pM_mulVec
import Theorems.hex_f3.hex_2f.Thm_Formalism_L2_SG_Pf_NcX_IntWittAlg_rT_mem
import Theorems.hex_01.hex_75.Thm_Formalism_L2_SG_Pf_NcX_IntWittAlg_rT_mulVec
import Theorems.hex_11.hex_0d.Thm_Formalism_L2_SG_Pf_NcX_IntWittAlg_rT_preserves
import Theorems.hex_27.hex_a7.Thm_Formalism_L2_SG_Pf_NcX_IntWittAlg_unitary_of
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_43.hex_28.Thm_Formalism_UG_P_hform_mulVec
import Theorems.hex_95.hex_2c.Thm_P2M_Formalism_L2_SG_Pf_NcX_IntWittAlg_mul_mem__a50398a5ce23
import Theorems.hex_fd.hex_59.Thm_P2M_Formalism_L2_SG_Pf_NcX_IntWittAlg_one_mem__f32652a03d3f
import Theorems.hex_68.hex_bd.Thm_PI_UnitaryGroupMassFormula_MeasWCore_Memb_mapV_apply
import Theorems.hex_e0.hex_8e.Thm_PI_VolStabW_TopoGram_hform_mulVec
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
attribute [local simp] PI.UnitaryGroupMassFormula.MeasWCore.Memb.mapV_apply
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcX Formalism.L2.SG.Pf.NcX.IntWittAlg
open Matrix Formalism.UG
namespace Formalism.L2.SG.Pf.NcX.IntWittAlg
theorem _root_.solution : Formalism.L2.SG.Pf.NcX.IntWittPf.AlgWitt := by
  intro S _ s O hs hsO n J J' hJ hJJ hJO hJ'O a β β' hβ hβ' hββ hch x y hx hy hxx hyy
  have hconj := hform_conj s J hs hJ

  have mkGL : ∀ M : Matrix (Fin n) (Fin n) S, cT s M * J * M = J → (∀ i j, M i j ∈ O) →
      ∃ g : GL (Fin n) S, (g : Matrix (Fin n) (Fin n) S) = M ∧ g ∈ UJ s J ∧
        ∀ i j, ((g⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) i j ∈ O := by
    intro M hM hMO
    have hL : (J' * cT s M * J) * M = 1 := by
      calc (J' * cT s M * J) * M = J' * (cT s M * J * M) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hM, hJJ]
    have hR : M * (J' * cT s M * J) = 1 := mul_eq_one_comm.mp hL
    refine ⟨⟨M, J' * cT s M * J, hR, hL⟩, rfl, hM, ?_⟩
    intro i j
    show (J' * cT s M * J) i j ∈ O
    exact mul_mem' O _ _ (mul_mem' O _ _ hJ'O (cT_mem O s hsO M hMO)) hJO i j
  have hsβ : ∀ i, s (β i) = β i := by
    intro i
    have := hconj (y i) (y i)
    rw [hyy i i, if_pos rfl] at this
    exact this
  have hsβ' : ∀ i, s (β' i) = β' i := by
    intro i
    calc s (β' i) = s (β' i) * (β i * β' i) := by rw [hββ, mul_one]
      _ = s (β i * β' i) * β' i := by rw [map_mul, hsβ]; ring
      _ = β' i := by rw [hββ, map_one, one_mul]
  have main : ∀ m ≤ a, ∃ g : GL (Fin n) S, g ∈ UJ s J ∧ (∀ i j, (g : Matrix (Fin n) (Fin n) S) i j ∈ O) ∧
      (∀ i j, ((g⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) i j ∈ O) ∧
      ∀ i : Fin a, i.val < m → (g : Matrix (Fin n) (Fin n) S) *ᵥ y i = x i := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨1, (UJ s J).one_mem, ?_, ?_, fun i h => absurd h (Nat.not_lt_zero _)⟩
      · intro i j; rw [Units.val_one]; exact one_mem' O i j
      · intro i j; rw [inv_one, Units.val_one]; exact one_mem' O i j
    | succ m ih =>
      intro hm
      obtain ⟨g, hg, hgO, hgiO, hgy⟩ := ih (by omega)
      let i0 : Fin a := ⟨m, by omega⟩
      set G := (g : Matrix (Fin n) (Fin n) S) with hG
      set Gi := ((g⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) with hGi
      have hGiG : Gi * G = 1 := by rw [hG, hGi, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      have hGGi : G * Gi = 1 := by rw [hG, hGi, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      have hgi : g⁻¹ ∈ UJ s J := (UJ s J).inv_mem hg
      have hGiU : ∀ z w, hform s J (Gi *ᵥ z) (Gi *ᵥ w) = hform s J z w := by
        intro z w
        rw [PI.VolStabW.TopoGram.hform_mulVec]
        exact congrArg (fun K => hform s K z w) hgi
      have hyGi : ∀ i : Fin a, i.val < m → Gi *ᵥ x i = y i := by
        intro i hi
        rw [← hgy i hi, mulVec_mulVec, hGiG, one_mulVec]
      set xp := Gi *ᵥ x i0 with hxpdef
      have hxpO : ∀ k, xp k ∈ O := mulVec_mem O _ hgiO _ (hx i0)
      have hxpy : ∀ i : Fin a, i.val < m → hform s J xp (y i) = 0 := by
        intro i hi
        rw [hxpdef, ← hyGi i hi, hGiU, hxx, if_neg]
        intro h; rw [← h] at hi; exact lt_irrefl _ hi
      have hxpxp : hform s J xp xp = hform s J (y i0) (y i0) := by
        rw [hxpdef, hGiU, hxx, hyy, if_pos rfl]
      have htO : hform s J xp (y i0) ∈ O := hform_mem O s hsO J hJO _ _ hxpO (hy i0)
      obtain ⟨lam, hlamO, hlam, ci, hciO, hci⟩ := hch i0 _ htO
      have hβ0 : β i0 = hform s J (y i0) (y i0) := by rw [hyy, if_pos rfl]
      set c := hform s J (y i0) (y i0) - s lam * hform s J xp (y i0) with hcdef
      have e2 : ci * c = 1 := by rw [mul_comm, hcdef, ← hβ0]; exact hci
      set u := y i0 - lam • xp with hudef
      have huO : ∀ k, u k ∈ O := by
        intro k
        simp only [hudef, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        exact O.sub_mem (hy i0 k) (O.mul_mem hlamO (hxpO k))
      have hux : hform s J u (y i0) = c := by
        rw [hudef, hform_sub_left, hform_smul_left]
      have huu : hform s J u u = c + s c := by
        rw [hudef, hcdef]
        simp only [hform_sub_left, hform_sub_right, hform_smul_left, hform_smul_right, map_sub, map_mul, hs,
          hconj]
        linear_combination (s lam * lam) * hxpxp + hform s J (y i0) (y i0) * hlam
      have huy : ∀ i : Fin a, i.val < m → hform s J u (y i) = 0 := by
        intro i hi
        rw [hudef, hform_sub_left, hform_smul_left, hxpy i hi, hyy, if_neg, mul_zero, sub_zero]
        intro h; rw [← h] at hi; exact lt_irrefl _ hi

      set T := rT s J u ci lam with hTdef
      have hTy0 : T *ᵥ y i0 = xp := by
        rw [hTdef, rT_mulVec, hux, e2, one_smul, hudef, sub_sub_cancel, smul_smul, mul_comm, hlam, one_smul]
      have hTy : ∀ i : Fin a, i.val < m → T *ᵥ y i = s lam • y i := by
        intro i hi
        rw [hTdef, rT_mulVec, huy i hi, mul_zero, zero_smul, sub_zero]
      have hTU := rT_preserves s J hs hJ u c ci lam hlam huu e2

      let t : Finset (Fin a) := Finset.univ.filter (fun i => i.val < m)
      have hmt : ∀ i, i ∈ t ↔ i.val < m := fun i => by simp [t]
      set Pm := pM s J t y β' with hPm
      set Dm := (1 : Matrix (Fin n) (Fin n) S) + (lam - 1) • Pm with hDm
      have hPy : ∀ i : Fin a, i.val < m → Pm *ᵥ y i = y i := by
        intro i hi
        rw [hPm, pM_mulVec, Finset.sum_eq_single i]
        · rw [hyy, if_pos rfl, mul_comm, hββ, one_smul]
        · intro j _ hji
          rw [hyy, if_neg hji, mul_zero, zero_smul]
        · intro h; exact absurd ((hmt i).2 hi) h
      have hPy0 : Pm *ᵥ y i0 = 0 := by
        rw [hPm, pM_mulVec]
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [hyy, if_neg, mul_zero, zero_smul]
        intro h; have := (hmt j).1 hj; rw [h] at this; exact lt_irrefl _ this
      have hDy : ∀ i : Fin a, i.val < m → Dm *ᵥ y i = lam • y i := by
        intro i hi
        rw [hDm, add_mulVec, one_mulVec, smul_mulVec, hPy i hi, sub_smul, one_smul]
        abel
      have hDy0 : Dm *ᵥ y i0 = y i0 := by
        rw [hDm, add_mulVec, one_mulVec, smul_mulVec, hPy0, smul_zero, add_zero]
      have hDU : ∀ z w, hform s J (Dm *ᵥ z) (Dm *ᵥ w) = hform s J z w := by
        intro z w
        set p := ∑ j ∈ t, β' j * hform s J (y j) w * hform s J z (y j) with hp
        have h1 : hform s J z (Pm *ᵥ w) = p := by
          rw [hPm, pM_mulVec, hform_sum_right]
        have h2 : hform s J (Pm *ᵥ z) w = p := by
          rw [hPm, pM_mulVec, hform_sum_left, hp]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, hsβ', hconj]
          ring
        have h3 : hform s J (Pm *ᵥ z) (Pm *ᵥ w) = p := by
          rw [hPm, pM_mulVec, hform_sum_left, hp]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [← hPm, pM_mulVec, hform_sum_right, Finset.sum_eq_single j]
          · rw [hyy, if_pos rfl, map_mul, hsβ', hconj]
            linear_combination (β' j * hform s J (y j) w * hform s J z (y j)) * hββ j
          · intro l _ hlj
            rw [hyy, if_neg (Ne.symm hlj), mul_zero]
          · intro h; exact absurd hj h
        rw [hDm, add_mulVec, add_mulVec, one_mulVec, one_mulVec, smul_mulVec, smul_mulVec, hform_add_left,
          hform_add_right, hform_add_right, hform_smul_left, hform_smul_left, hform_smul_right, hform_smul_right,
          h1, h2, h3, map_sub, map_one]
        linear_combination p * hlam

      set M := T * Dm with hM
      have hMU : cT s M * J * M = J := by
        refine unitary_of s J M fun z w => ?_
        rw [hM, ← mulVec_mulVec, ← mulVec_mulVec, hTU, hDU]
      have hMO : ∀ i j, M i j ∈ O := by
        intro i j
        refine mul_mem' O _ _ (rT_mem O s hsO J hJO u huO ci lam hciO hlamO) ?_ i j
        intro i j
        simp only [hDm, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        exact O.add_mem (one_mem' O i j) (O.mul_mem (O.sub_mem hlamO O.one_mem)
          (pM_mem O s hsO J hJO t y hy β' hβ' i j))
      obtain ⟨g', hg'M, hg'U, hg'iO⟩ := mkGL M hMU hMO
      refine ⟨g * g', (UJ s J).mul_mem hg hg'U, ?_, ?_, ?_⟩
      · intro i j
        rw [Units.val_mul, hg'M]
        exact mul_mem' O _ _ hgO hMO i j
      · intro i j
        rw [_root_.mul_inv_rev, Units.val_mul]
        exact mul_mem' O _ _ hg'iO hgiO i j
      · intro i hi
        rw [Units.val_mul, hg'M, ← mulVec_mulVec, hM, ← mulVec_mulVec]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
        · rw [hDy i hi, mulVec_smul, hTy i hi, smul_smul, hlam, one_smul]
          exact hgy i hi
        · have : i = i0 := Fin.ext hi
          rw [this, hDy0, hTy0, hxpdef, mulVec_mulVec, ← hG, hGGi, one_mulVec]
  obtain ⟨g, hg, hgO, hgiO, hgy⟩ := main a le_rfl
  exact ⟨g, hg, hgO, hgiO, fun i => hgy i i.2⟩
end Formalism.L2.SG.Pf.NcX.IntWittAlg
