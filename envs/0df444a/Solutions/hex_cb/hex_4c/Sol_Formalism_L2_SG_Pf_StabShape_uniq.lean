-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabShape.uniq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:11:52.230418+00:00
-- url     : https://prove2.me/submissions/625eafd7-a997-412e-8e5e-0fbd9eefff8d

import Mathlib
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_59.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_CntLocal
import Definitions.hex_69.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StabLoc
import Theorems.hex_36.hex_fe.Thm_Formalism_L2_SG_Pf_StabShape_pair_unique
import Theorems.hex_49.hex_53.Thm_Formalism_L2_SG_Pf_StabShape_frFac_unit
import Theorems.hex_fa.hex_6f.Thm_Formalism_L2_SG_Pf_StabShape_zzp_none
import Theorems.hex_97.hex_e9.Thm_Formalism_L2_SG_Pf_StabShape_zzp_some
import Theorems.hex_a3.hex_12.Thm_Formalism_L2_SG_Pf_StabShape_split_units
import Theorems.hex_80.hex_50.Thm_Formalism_L2_SG_Pf_StabShape_q_ne
import Theorems.hex_0e.hex_81.Thm_Formalism_L2_SG_Pf_StabShape_move
import Theorems.hex_a4.hex_15.Thm_Formalism_L2_SG_Pf_StabShape_zLoc_single
import Theorems.hex_34.hex_db.Thm_Formalism_L2_SG_Pf_StabShape_zLoc_zero
import Theorems.hex_9f.hex_b4.Thm_Formalism_L2_SG_Pf_StabShape_lOf_diag
import Theorems.hex_3f.hex_0a.Thm_P2M_Formalism_L2_SG_Pf_StabShape__Of_diag_6d0ef6a86407
import Theorems.hex_e5.hex_d7.Thm_Formalism_L2_SG_Pf_StabShape_linG_zero
import Theorems.hex_4c.hex_19.Thm_Formalism_L2_SG_Pf_StabShape_cx_mul
import Theorems.hex_6d.hex_cb.Thm_Formalism_L2_SG_Pf_StabShape_cy_mul
import Theorems.hex_a1.hex_38.Thm_Formalism_L2_SG_Pf_StabShape_eq_of_cxy
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabShape
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups
open Formalism.L2.SG.PairVal Formalism.L2.SG.CntLocal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (δ : ∀ p : PlF D, (D.s.atP p).Fp)
  (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
variable (u u' : D.what₂.Word)
namespace Formalism.L2.SG.Pf.StabShape
theorem _root_.solution {p : PlF D} (hA : Agree δ M p) (a b : MatR D) (ha : IsLoUni a) (hb : IsUpUni b)
    (l ρ : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (D.s.atP p).Ep) (hl : ∀ i, l i i = 1) (hρ : ∀ i, ρ i i = 1)
    (h : ∀ Z : MatZ D, ZZP (M := M) δ u u' p (ZhatOM (a * ZhatOM Z * b)) = l * ZZP (M := M) δ u u' p Z * ρ) :
    l = lOf δ M p a b ∧ ρ = ρOf δ M p a b := by
  have hm := fun Z => (h Z).symm.trans (move δ M u u' hA a b ha hb Z)
  cases hs : (M p).split with
  | none =>
    have key : ∀ i j, l * Matrix.single i j (frFac δ p j * (M p).L.cj (frFac δ p i)) * ρ =
        lOf δ M p a b * Matrix.single i j (frFac δ p j * (M p).L.cj (frFac δ p i)) * ρOf δ M p a b := by
      intro i j
      have := hm (Matrix.single i j 1)
      rw [zzp_none δ M u u' hs, zLoc_single] at this
      exact this
    exact pair_unique _ _ _ _ (ρOf_diag δ M hA a b ha hb) hρ (lOf_diag δ M hA a b ha hb) hl _
      (fun i j => (frFac_unit δ M hA j).mul ((frFac_unit δ M hA i).map _)) key
  | some g =>
    set C := Matrix.single (Fin.last D.R.rS) (Fin.last D.R.rS)
        (g.e.symm (-(((D.mem u).A.T : ℕ) : (D.s.atP p).Fp) / (g.q : (D.s.atP p).Fp),
          (((D.mem u').A.T : ℕ) : (D.s.atP p).Fp) / (g.q : (D.s.atP p).Fp))) with hC
    set Lz := fun Z : MatZ D => linG g.e (g.q : (D.s.atP p).Fp)
        (zLoc (D.s.atP p).ιE ((M p).L.cj : (D.s.atP p).Ep →+* (D.s.atP p).Ep) (frFac δ p) Z) with hLz
    have hm' : ∀ Z, l * (Lz Z - C) * ρ = lOf δ M p a b * (Lz Z - C) * ρOf δ M p a b := by
      intro Z; have := hm Z; rw [zzp_some δ M u u' hs] at this; exact this
    have h0 := hm' 0
    simp only [hLz, zLoc_zero, linG_zero, zero_sub, Matrix.mul_neg, Matrix.neg_mul, neg_inj] at h0
    have hL : ∀ Z, l * Lz Z * ρ = lOf δ M p a b * Lz Z * ρOf δ M p a b := by
      intro Z
      have := hm' Z
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, h0] at this
      exact sub_left_injective this
    have hx := fun i => (split_units δ M hA g i).1
    have hy := fun i => (split_units δ M hA g i).2
    have hq := q_ne M g
    have Lx : ∀ i j, cx g.e (Lz (Matrix.single i j 1)) = Matrix.single i j
        ((g.e (frFac δ p j)).1 * (g.e (frFac δ p i)).2 / (g.q : (D.s.atP p).Fp)) := by
      intro i j
      ext x y
      simp only [cx, hLz, linG, zLoc_single, Matrix.map_apply, Matrix.of_apply, RingHom.comp_apply, RingHom.coe_fst,
        RingHom.coe_coe, AlgEquiv.apply_symm_apply, Matrix.single_apply]
      by_cases hxy : i = x ∧ j = y
      · obtain ⟨rfl, rfl⟩ := hxy; simp [g.e_cj]
      · simp [hxy]
    have Ly : ∀ i j, cy g.e (Lz (Matrix.single j i 1)) = Matrix.single i j
        (-((g.e (frFac δ p i)).2 * (g.e (frFac δ p j)).1 / (g.q : (D.s.atP p).Fp))) := by
      intro i j
      ext x y
      simp only [cy, hLz, linG, zLoc_single, Matrix.map_apply, Matrix.of_apply, RingHom.comp_apply, RingHom.coe_snd,
        RingHom.coe_coe, AlgEquiv.apply_symm_apply, Matrix.single_apply]
      by_cases hxy : i = x ∧ j = y
      · obtain ⟨rfl, rfl⟩ := hxy; simp [g.e_cj]
      · have : ¬ (j = y ∧ i = x) := fun h' => hxy ⟨h'.2, h'.1⟩
        simp [hxy, this]
    have diagx : ∀ (A : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (D.s.atP p).Ep), (∀ i, A i i = 1) →
        ∀ i, cx g.e A i i = 1 := by
      intro A hA' i; simp [cx, hA' i]
    have diagy : ∀ (A : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (D.s.atP p).Ep), (∀ i, A i i = 1) →
        ∀ i, cy g.e A i i = 1 := by
      intro A hA' i; simp [cy, hA' i]
    have ux : ∀ i j, IsUnit ((g.e (frFac δ p j)).1 * (g.e (frFac δ p i)).2 / (g.q : (D.s.atP p).Fp)) :=
      fun i j => isUnit_iff_ne_zero.2 (div_ne_zero (mul_ne_zero (hx j) (hy i)) hq)
    have uy : ∀ i j, IsUnit (-((g.e (frFac δ p i)).2 * (g.e (frFac δ p j)).1 / (g.q : (D.s.atP p).Fp))) :=
      fun i j => isUnit_iff_ne_zero.2 (neg_ne_zero.2 (div_ne_zero (mul_ne_zero (hy i) (hx j)) hq))
    have kx : ∀ i j, cx g.e l * Matrix.single i j ((g.e (frFac δ p j)).1 * (g.e (frFac δ p i)).2 / (g.q : (D.s.atP p).Fp)) *
        cx g.e ρ = cx g.e (lOf δ M p a b) *
          Matrix.single i j ((g.e (frFac δ p j)).1 * (g.e (frFac δ p i)).2 / (g.q : (D.s.atP p).Fp)) *
            cx g.e (ρOf δ M p a b) := by
      intro i j
      have := congrArg (cx g.e) (hL (Matrix.single i j 1))
      rwa [cx_mul, cx_mul, cx_mul, cx_mul, Lx] at this
    have ky : ∀ i j, cy g.e l * Matrix.single i j (-((g.e (frFac δ p i)).2 * (g.e (frFac δ p j)).1 / (g.q : (D.s.atP p).Fp))) *
        cy g.e ρ = cy g.e (lOf δ M p a b) *
          Matrix.single i j (-((g.e (frFac δ p i)).2 * (g.e (frFac δ p j)).1 / (g.q : (D.s.atP p).Fp))) *
            cy g.e (ρOf δ M p a b) := by
      intro i j
      have := congrArg (cy g.e) (hL (Matrix.single j i 1))
      rwa [cy_mul, cy_mul, cy_mul, cy_mul, Ly] at this
    obtain ⟨lx, ρx⟩ := pair_unique _ _ _ _ (diagx _ (ρOf_diag δ M hA a b ha hb)) (diagx _ hρ)
      (diagx _ (lOf_diag δ M hA a b ha hb)) (diagx _ hl) _ ux kx
    obtain ⟨ly, ρy⟩ := pair_unique _ _ _ _ (diagy _ (ρOf_diag δ M hA a b ha hb)) (diagy _ hρ)
      (diagy _ (lOf_diag δ M hA a b ha hb)) (diagy _ hl) _ uy ky
    exact ⟨eq_of_cxy g.e lx ly, eq_of_cxy g.e ρx ρy⟩
end Formalism.L2.SG.Pf.StabShape
