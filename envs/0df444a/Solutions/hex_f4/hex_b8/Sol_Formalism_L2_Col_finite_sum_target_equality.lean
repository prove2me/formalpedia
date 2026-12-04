-- Prove2me | solution 1 for Formalism.L2.Col.finite_sum_target_equality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:21:25.178536+00:00
-- url     : https://prove2.me/submissions/28d68443-5ebf-4edc-9c2f-b836e9effeed

import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_a4.hex_cc.Def_Formalism_LocalToGlobal_Columns_BlockTriangularMulVecMemPartialFlag
import Definitions.hex_1f.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnfoldingEquivalence_CompSymmComp
import Definitions.hex_cd.hex_06.Def_Formalism_LocalToGlobal_Columns_ReductionColumnStandardBasis
import Theorems.hex_ec.hex_10.Thm_Formalism_L2_Col_cq_rep
import Theorems.hex_b2.hex_c3.Thm_Formalism_L2_Col_cq_rep_unique
import Theorems.hex_c0.hex_32.Thm_Formalism_L2_Col_cq_sum_perm
import Theorems.hex_b0.hex_ca.Thm_Formalism_L2_Col_reduction_entry_lower_block
import Theorems.hex_01.hex_f1.Thm_Formalism_L2_Col_cq_r_XRow
import Theorems.hex_cf.hex_b3.Thm_Formalism_L2_Col_cq_bd_mono
import Theorems.hex_8a.hex_8d.Thm_Formalism_L2_Col_free_point_column_entry
import Theorems.hex_31.hex_3e.Thm_Formalism_L2_Col_cq_bd_mul
import Theorems.hex_9d.hex_4d.Thm_Formalism_L2_Col_cq_bd_add
import Theorems.hex_70.hex_97.Thm_Formalism_L2_Col_cq_bd_sub
import Theorems.hex_4e.hex_3d.Thm_Formalism_L2_Col_cq_bd_int
import Theorems.hex_49.hex_5f.Thm_Formalism_L2_Col_cq_bd_sum
import Theorems.hex_a0.hex_ea.Thm_Formalism_L2_Col_cq_ar
import Theorems.hex_0b.hex_8b.Thm_Formalism_L2_Col_arithmetic_index_inequality
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_9e.hex_14.Thm_Formalism_FG_InjVAux_Good_mul
import Theorems.hex_17.hex_2f.Thm_Formalism_FG_InjVAux_HasOrd_mul
import Theorems.hex_b2.hex_6e.Thm_Formalism_FG_InvIntVAux_Low_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_0f.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_CT_mul
import Theorems.hex_61.hex_81.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_Low_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_08.hex_70.Thm_Formalism_L2_Col_ciIntAt_neg
import Theorems.hex_b0.hex_27.Thm_Formalism_L2_Col_ciIntAt_one
import Theorems.hex_fc.hex_15.Thm_Formalism_L2_Col_ciIntAt_sub
import Theorems.hex_24.hex_b8.Thm_Formalism_L2_Col_ciIntAt_sum
import Theorems.hex_61.hex_43.Thm_Formalism_L2_Col_ciIntAt_zero
import Theorems.hex_37.hex_3c.Thm_Formalism_L2_Col_ciMem_stdAt
import Theorems.hex_d9.hex_6a.Thm_Formalism_L2_Col_ciQ_ne_zero
import Theorems.hex_7a.hex_86.Thm_Formalism_L2_Col_ciSingle_mem
import Theorems.hex_5b.hex_3f.Thm_Formalism_L2_Col_ocbS_atN_of_lt
import Theorems.hex_c3.hex_75.Thm_Formalism_L2_Col_ocbS_eN_single
import Theorems.hex_12.hex_ec.Thm_Formalism_L2_Col_residue_linearEquiv_apply_eq_sum
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_3a.hex_97.Thm_Formalism_L2_Ker_IntOff_mul
import Theorems.hex_54.hex_d0.Thm_Formalism_L2_Ker_SNum_mul
import Theorems.hex_fe.hex_f2.Thm_Formalism_L2_Th1_A_CubeR_mem_range
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_7b.hex_47.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_mul
import Theorems.hex_30.hex_54.Thm_Formalism_L2_Th1_E_AnaSys_Rd_mul
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_13.hex_76.Thm_Formalism_L2_Th1_F_TaylorWp_T_mul
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_ba.hex_3d.Thm_Formalism_LT_CoeffP_Bd_mul
import Theorems.hex_b7.hex_dd.Thm_Formalism_LT_InvIntP_Low_mul
import Theorems.hex_88.hex_3a.Thm_Formalism_LT_LTL_Cong_mul
import Theorems.hex_b2.hex_88.Thm_Formalism_LT_LTL_Near_mul
import Theorems.hex_70.hex_47.Thm_Formalism_MainNotions_GL3Columns_IsRatU_mul
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
import Theorems.hex_c3.hex_bd.Thm_PI_UnfoldEquiv_UnitaryGroupMassFormula_Q_map
import Theorems.hex_47.hex_72.Thm_PI_UnfoldEquiv_UnitaryGroupMassFormula_chArg_map
import Theorems.hex_58.hex_be.Thm_PI_UnfoldEquiv_UnitaryGroupMassFormula_fillMatrix_extractFree
import Theorems.hex_69.hex_74.Thm_PI_UnfoldEquiv_UnitaryGroupMassFormula_isFillOf_fillMatrix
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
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
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Classical
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
set_option maxHeartbeats 1600000
namespace Formalism.L2.Col
theorem _root_.solution (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hu : ((q : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) (hp : q.Prime)
    (hcard : Nat.card (𝓞 E ⧸ P.asIdeal) = q) {K : Type} [Field K] {n' n c : ℕ} (psi : E → K) {D a b e A B : ℕ}
    (hadd : ∀ x y : E, IntAt P ((q : E) ^ D * x) → IntAt P ((q : E) ^ D * y) → psi (x + y) = psi x * psi y)
    (hint : ∀ x : E, IntAt P x → psi x = 1) (Ψ : Loc.SF E K (n' + (c + 1)) (n + c))
    (hsupp : ∀ x, Ψ x ≠ 0 → ∀ s l, IntAt P ((q : E) ^ a * x (Pi.single s 1) l)) (haD : a ≤ D)
    (hinv : ∀ x z, (∀ s l, IntAt P (((q : E) ^ b)⁻¹ * z (Pi.single s 1) l)) → Ψ (x + z) = Ψ x)
    (r : Sp E (n + c) ≃ₗ[E] Sp E (n + c)) (hr : r ∈ Loc.R1 E n c) (g : Sp E n ≃ₗ[E] Sp E n) (hgI : g ∈ GLint E n P)
    (hg : ∀ x, r (Loc.inX E n c x) = Loc.inX E n c (g x)) (hre : ∀ s l, IntAt P ((q : E) ^ e * r (Pi.single s 1) l))
    (heD : e ≤ D) (hA : a + (c + 1) * e ≤ A) (hbB : b ≤ B) (wt : K) (y : HomE E n' n) :
    Loc.E1 (n' := n') (c' := c + 1) (n := n) (c := c) psi (LocE.valsQ E q A B) wt (fun x => Ψ (r.toLinearMap ∘ₗ x)) y =
      psi (Loc.n1Arg r) * Loc.E1 (n' := n') (c' := c + 1) (n := n) (c := c) psi (LocE.valsQ E q A B) wt Ψ (g.toLinearMap ∘ₗ y) := by
  have hq0 : (q : E) ≠ 0 := ciQ_ne_zero hu
  let ι := Loc.FC n' (c + 1) n c
  let V : Finset (ι → E) := Fintype.piFinset fun _ : ι => LocE.valsQ E q A B
  let Z : (ι → E) → Fin (n' + (c + 1)) → Fin (n + c) → E := fun t s => Loc.xx1 y t (Pi.single s 1)
  let T : (ι → E) → (ι → E) := fun t p => r (Z t p.1.2) p.1.1
  let y' := g.toLinearMap ∘ₗ y
  let G : (ι → E) → K := fun u =>
    Ψ (Loc.xx1 y' u) * psi (-Loc.chArg (n' := n') (c' := c + 1) (n := n) (c := c) (Loc.xx1 y' u))
  let bnd : Fin (n + c) → ℕ := fun m => a + (c - cqLev n m.1) * e
  let box : (ι → E) → Prop := fun t => ∀ p : ι, IntAt P ((q : E) ^ bnd p.1.1 * t p)

  have hxx : ∀ t, r.toLinearMap ∘ₗ Loc.xx1 y t = Loc.xx1 y' (T t) := fun t =>
    (PI.UnfoldEquiv.UnitaryGroupMassFormula.fillMatrix_extractFree (PI.UnfoldEquiv.UnitaryGroupMassFormula.Q_map hr.1 hg (PI.UnfoldEquiv.UnitaryGroupMassFormula.isFillOf_fillMatrix y t))).symm
  have hch : ∀ t, Loc.chArg (n' := n') (c' := c + 1) (n := n) (c := c) (r.toLinearMap ∘ₗ Loc.xx1 y t) =
      Loc.chArg (n' := n') (c' := c + 1) (n := n) (c := c) (Loc.xx1 y t) + Loc.n1Arg r :=
    fun t => PI.UnfoldEquiv.UnitaryGroupMassFormula.chArg_map hr.1 (PI.UnfoldEquiv.UnitaryGroupMassFormula.isFillOf_fillMatrix y t)

  have hlevA : ∀ i : Fin c, cqLev n (Fin.natAdd n i).1 = i.1 + 1 := fun i => by
    unfold cqLev; rw [if_neg (by simp)]; simp
  have hlevX : ∀ j : Fin n, cqLev n (Fin.castAdd c j).1 = 0 := fun j => by
    unfold cqLev; rw [if_pos (by simp)]
  have hre' : ∀ (i : ℕ) (hi : n + i < n + c) (l : Fin (n + c)), IntAt P ((q : E) ^ e * r (Loc.eN E (n + c) (n + i)) l) := by
    intro i hi l
    rw [ocbS_eN_single hi]
    exact hre _ _
  have hcol : ∀ t (p : ι), Z t p.1.2 p.1.1 = t p := fun t p => by
    show Loc.xx1 y t (Pi.single p.1.2 1) p.1.1 = t p
    rw [free_point_column_entry, dif_pos p.2]
  have hfreeS : ∀ p : ι, n' ≤ p.1.2.1 := fun p => p.2.1
  have hXfree : ∀ (p : ι) (j : Fin n), Loc.IsFree n' n c (Fin.castAdd c j).1 p.1.2.1 := fun p j => by
    have h := p.2
    unfold Loc.IsFree at h ⊢
    simp only [Fin.coe_castAdd]
    have := j.2
    omega
  have hbase : ∀ (s : Fin (n' + (c + 1))) (m : Fin (n + c)), n' ≤ s.1 → IntAt P (PI.UnfoldEquiv.UnitaryGroupMassFormula.base y m s) := by
    intro s m hs
    unfold PI.UnfoldEquiv.UnitaryGroupMassFormula.base
    rw [dif_neg (by omega)]
    split_ifs
    · exact ciIntAt_one
    · exact ciIntAt_zero
  have hZbd : ∀ t, box t → ∀ (p : ι) (m : Fin (n + c)), IntAt P ((q : E) ^ bnd m * Z t p.1.2 m) := by
    intro t ht p m
    show IntAt P ((q : E) ^ bnd m * Loc.xx1 y t (Pi.single p.1.2 1) m)
    rw [free_point_column_entry]
    split_ifs with hf
    · exact ht ⟨(m, p.1.2), hf⟩
    · exact cq_bd_int _ (hbase _ _ (hfreeS p))
  have hgE : ∀ (j l : Fin n), IntAt P (g (Pi.single j 1) l) := fun j l =>
    (ciMem_stdAt P _).1 ((hgI _).2 (ciSingle_mem j)) l
  have hgE' : ∀ (j l : Fin n), IntAt P (g.symm (Pi.single j 1) l) := fun j l =>
    (ciMem_stdAt P _).1 (((Subgroup.inv_mem _ hgI : g⁻¹ ∈ GLint E n P) _).2 (ciSingle_mem j)) l

  have hTaux : ∀ t (p : ι) (v : Fin c), p.1.1 = Fin.natAdd n v → T t p = t p +
      ∑ i : Fin c, if v.1 < i.1 then Z t p.1.2 (Fin.natAdd n i) * r (Loc.eN E (n + c) (n + i.1)) (Fin.natAdd n v) else 0 := by
    intro t p v hv
    show r (Z t p.1.2) p.1.1 = _
    rw [hv, reduction_entry_lower_block hr.1 hg, ← hv, hcol]
  have hTX : ∀ t (p : ι) (l0 : Fin n), p.1.1 = Fin.castAdd c l0 → T t p =
      g (fun j => Z t p.1.2 (Fin.castAdd c j)) l0 +
        ∑ i : Fin c, Z t p.1.2 (Fin.natAdd n i) * r (Loc.eN E (n + c) (n + i.1)) (Fin.castAdd c l0) := by
    intro t p l0 hl0
    show r (Z t p.1.2) p.1.1 = _
    rw [hl0, cq_r_XRow hg]
  have hrow : ∀ p : ι, (∃ v : Fin c, p.1.1 = Fin.natAdd n v) ∨ ∃ l0 : Fin n, p.1.1 = Fin.castAdd c l0 := by
    intro p
    by_cases hl : p.1.1.1 < n
    · exact Or.inr ⟨⟨p.1.1.1, hl⟩, Fin.ext rfl⟩
    · exact Or.inl ⟨⟨p.1.1.1 - n, by have := p.1.1.2; omega⟩, Fin.ext (by simp; omega)⟩
  have hTbd : ∀ t, box t → ∀ p, IntAt P ((q : E) ^ bnd p.1.1 * T t p) := by
    intro t ht p
    rcases hrow p with ⟨v, hv⟩ | ⟨l0, hl0⟩
    · have hb : bnd p.1.1 = a + (c - (v.1 + 1)) * e := by
        show a + (c - cqLev n p.1.1.1) * e = _
        rw [hv, hlevA]
      rw [hTaux t p v hv, hb]
      refine cq_bd_add ?_ (cq_bd_sum _ _ fun i _ => ?_)
      · have := ht p
        rwa [hb] at this
      · split_ifs with hvi
        · have h1 := hZbd t ht p (Fin.natAdd n i)
          have hbi : bnd (Fin.natAdd n i) = a + (c - (i.1 + 1)) * e := by
            show a + (c - cqLev n (Fin.natAdd n i).1) * e = _
            rw [hlevA]
          rw [hbi] at h1
          exact cq_bd_mono (cq_bd_mul h1 (hre' i.1 (by omega) _)) (cq_ar hvi i.2)
        · rw [mul_zero]
          exact ciIntAt_zero
    · have hb : bnd p.1.1 = a + c * e := by
        show a + (c - cqLev n p.1.1.1) * e = _
        rw [hl0, hlevX, Nat.sub_zero]
      rw [hTX t p l0 hl0, hb]
      refine cq_bd_add ?_ (cq_bd_sum _ _ fun i _ => ?_)
      · rw [residue_linearEquiv_apply_eq_sum g]
        refine cq_bd_sum _ _ fun j _ => ?_
        have h1 := hZbd t ht p (Fin.castAdd c j)
        have hbj : bnd (Fin.castAdd c j) = a + c * e := by
          show a + (c - cqLev n (Fin.castAdd c j).1) * e = _
          rw [hlevX, Nat.sub_zero]
        rw [hbj] at h1
        have h2 := cq_bd_mul (cq_bd_int 0 (hgE j l0)) h1
        rwa [zero_add] at h2
      · have h1 := hZbd t ht p (Fin.natAdd n i)
        have hbi : bnd (Fin.natAdd n i) = a + (c - (i.1 + 1)) * e := by
          show a + (c - cqLev n (Fin.natAdd n i).1) * e = _
          rw [hlevA]
        rw [hbi] at h1
        exact cq_bd_mono (cq_bd_mul h1 (hre' i.1 (by omega) _)) (arithmetic_index_inequality i.2)
  have hbA : ∀ m : Fin (n + c), bnd m ≤ A := by
    intro m
    have : (c - cqLev n m.1) * e ≤ (c + 1) * e := Nat.mul_le_mul_right e (by omega)
    show a + (c - cqLev n m.1) * e ≤ A
    omega
  let ρ : E → E := fun x => if h : IntAt P ((q : E) ^ A * x) then Classical.choose (cq_rep hq hu hp hcard A B x h) else x
  have hρ : ∀ x, IntAt P ((q : E) ^ A * x) → ρ x ∈ LocE.valsQ E q A B ∧ IntAt P ((x - ρ x) / (q : E) ^ B) := by
    intro x h
    simp only [ρ, dif_pos h]
    exact Classical.choose_spec (cq_rep hq hu hp hcard A B x h)
  let σ : (ι → E) → (ι → E) := fun t p => ρ (T t p)
  let W : Finset (ι → E) := V.filter box

  have hσW : ∀ t ∈ W, σ t ∈ W := by
    intro t ht
    obtain ⟨-, htb⟩ := Finset.mem_filter.1 ht
    have hT := hTbd t htb
    refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun p => (hρ _ (cq_bd_mono (hT p) (hbA _))).1, fun p => ?_⟩
    have h2 := (hρ _ (cq_bd_mono (hT p) (hbA _))).2
    show IntAt P ((q : E) ^ bnd p.1.1 * ρ (T t p))
    have e1 : (q : E) ^ bnd p.1.1 * ρ (T t p) =
        (q : E) ^ bnd p.1.1 * T t p - (q : E) ^ (bnd p.1.1 + B) * ((T t p - ρ (T t p)) / (q : E) ^ B) := by
      rw [pow_add]
      field_simp
      ring
    rw [e1]
    exact ciIntAt_sub (hT p) (cq_bd_int _ h2)

  have hinj : Set.InjOn σ W := by
    intro t ht t' ht' hσ
    obtain ⟨htV, htb⟩ := Finset.mem_filter.1 ht
    obtain ⟨htV', htb'⟩ := Finset.mem_filter.1 ht'
    have hd : ∀ p, IntAt P ((T t p - T t' p) / (q : E) ^ B) := fun p => by
      have h1 := (hρ _ (cq_bd_mono (hTbd t htb p) (hbA _))).2
      have h2 := (hρ _ (cq_bd_mono (hTbd t' htb' p) (hbA _))).2
      have he : ρ (T t p) = ρ (T t' p) := congrFun hσ p
      have e1 : (T t p - T t' p) / (q : E) ^ B = (T t p - ρ (T t p)) / (q : E) ^ B - (T t' p - ρ (T t' p)) / (q : E) ^ B := by
        rw [he]
        ring
      rw [e1]
      exact ciIntAt_sub h1 h2
    have hvals : ∀ p, t p ∈ LocE.valsQ E q A B ∧ t' p ∈ LocE.valsQ E q A B :=
      fun p => ⟨Fintype.mem_piFinset.1 htV p, Fintype.mem_piFinset.1 htV' p⟩
    have hA' : ∀ k, ∀ p : ι, ∀ v : Fin c, p.1.1 = Fin.natAdd n v → c - v.1 = k → t p = t' p := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro p v hv hk
        have e2 : T t p - T t' p = t p - t' p := by
          rw [hTaux t p v hv, hTaux t' p v hv]
          have hs : ∀ i : Fin c, (if v.1 < i.1 then Z t p.1.2 (Fin.natAdd n i) * r (Loc.eN E (n + c) (n + i.1)) (Fin.natAdd n v) else 0) =
              (if v.1 < i.1 then Z t' p.1.2 (Fin.natAdd n i) * r (Loc.eN E (n + c) (n + i.1)) (Fin.natAdd n v) else 0) := by
            intro i
            split_ifs with hvi
            · congr 1
              show Loc.xx1 y t (Pi.single p.1.2 1) (Fin.natAdd n i) = Loc.xx1 y t' (Pi.single p.1.2 1) (Fin.natAdd n i)
              rw [free_point_column_entry, free_point_column_entry]
              split_ifs with hf
              · exact ih (c - i.1) (by omega) ⟨(Fin.natAdd n i, p.1.2), hf⟩ i rfl rfl
              · rfl
            · rfl
          rw [Finset.sum_congr rfl (fun i _ => hs i)]
          ring
        have h3 := hd p
        rw [e2] at h3
        exact cq_rep_unique hq hu hp (hvals p).1 (hvals p).2 h3
    funext p
    rcases hrow p with ⟨v, hv⟩ | ⟨l0, hl0⟩
    · exact hA' _ p v hv rfl
    · have hZaux : ∀ i : Fin c, Z t p.1.2 (Fin.natAdd n i) = Z t' p.1.2 (Fin.natAdd n i) := fun i => by
        show Loc.xx1 y t (Pi.single p.1.2 1) (Fin.natAdd n i) = Loc.xx1 y t' (Pi.single p.1.2 1) (Fin.natAdd n i)
        rw [free_point_column_entry, free_point_column_entry]
        split_ifs with hf
        · exact hA' _ ⟨(Fin.natAdd n i, p.1.2), hf⟩ i rfl rfl
        · rfl
      have hgΔ : ∀ l1 : Fin n, IntAt P ((g (fun j => Z t p.1.2 (Fin.castAdd c j)) l1 -
          g (fun j => Z t' p.1.2 (Fin.castAdd c j)) l1) / (q : E) ^ B) := by
        intro l1
        let p1 : ι := ⟨(Fin.castAdd c l1, p.1.2), hXfree p l1⟩
        have e3 : T t p1 - T t' p1 = g (fun j => Z t p.1.2 (Fin.castAdd c j)) l1 - g (fun j => Z t' p.1.2 (Fin.castAdd c j)) l1 := by
          rw [hTX t p1 l1 rfl, hTX t' p1 l1 rfl]
          show g (fun j => Z t p.1.2 (Fin.castAdd c j)) l1 + ∑ i : Fin c, Z t p.1.2 (Fin.natAdd n i) * r (Loc.eN E (n + c) (n + i.1)) (Fin.castAdd c l1) -
            (g (fun j => Z t' p.1.2 (Fin.castAdd c j)) l1 + ∑ i : Fin c, Z t' p.1.2 (Fin.natAdd n i) * r (Loc.eN E (n + c) (n + i.1)) (Fin.castAdd c l1)) = _
          rw [Finset.sum_congr rfl (fun i _ => by rw [hZaux i])]
          ring
        have h3 := hd p1
        rwa [e3] at h3
      have hΔ : ∀ j : Fin n, IntAt P ((Z t p.1.2 (Fin.castAdd c j) - Z t' p.1.2 (Fin.castAdd c j)) / (q : E) ^ B) := by
        intro j
        have e4 : Z t p.1.2 (Fin.castAdd c j) - Z t' p.1.2 (Fin.castAdd c j) =
            g.symm (g (fun j => Z t p.1.2 (Fin.castAdd c j)) - g (fun j => Z t' p.1.2 (Fin.castAdd c j))) j := by
          rw [← map_sub, LinearEquiv.symm_apply_apply]
          rfl
        rw [e4, residue_linearEquiv_apply_eq_sum g.symm, Finset.sum_div]
        refine ciIntAt_sum _ _ fun l1 _ => ?_
        rw [mul_div_assoc, Pi.sub_apply]
        exact (hgE' l1 j).mul (hgΔ l1)
      have e5 : t p - t' p = Z t p.1.2 (Fin.castAdd c l0) - Z t' p.1.2 (Fin.castAdd c l0) := by
        rw [← hl0, hcol, hcol]
      have h3 := hΔ l0
      rw [← e5] at h3
      exact cq_rep_unique hq hu hp (hvals p).1 (hvals p).2 h3

  have hT_W : ∀ t ∈ V, G (T t) ≠ 0 → t ∈ W := by
    intro t htV hG
    have hΨ : Ψ (Loc.xx1 y' (T t)) ≠ 0 := fun h => hG (by show Ψ _ * _ = 0; rw [h, zero_mul])
    have hS := hsupp _ hΨ
    have hTa : ∀ p : ι, IntAt P ((q : E) ^ a * T t p) := fun p => by
      have h1 := hS p.1.2 p.1.1
      rwa [free_point_column_entry, dif_pos p.2] at h1
    have hA' : ∀ k, ∀ p : ι, ∀ v : Fin c, p.1.1 = Fin.natAdd n v → c - v.1 = k →
        IntAt P ((q : E) ^ (a + (c - (v.1 + 1)) * e) * t p) := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro p v hv hk
        have e2 : t p = T t p - ∑ i : Fin c, (if v.1 < i.1 then Z t p.1.2 (Fin.natAdd n i) *
            r (Loc.eN E (n + c) (n + i.1)) (Fin.natAdd n v) else 0) := by
          rw [hTaux t p v hv]
          ring
        rw [e2]
        refine cq_bd_sub (cq_bd_mono (hTa p) (by omega)) (cq_bd_sum _ _ fun i _ => ?_)
        split_ifs with hvi
        · have hZi : IntAt P ((q : E) ^ (a + (c - (i.1 + 1)) * e) * Z t p.1.2 (Fin.natAdd n i)) := by
            show IntAt P (_ * Loc.xx1 y t (Pi.single p.1.2 1) (Fin.natAdd n i))
            rw [free_point_column_entry]
            split_ifs with hf
            · exact ih (c - i.1) (by omega) ⟨(Fin.natAdd n i, p.1.2), hf⟩ i rfl rfl
            · exact cq_bd_int _ (hbase _ _ (hfreeS p))
          exact cq_bd_mono (cq_bd_mul hZi (hre' i.1 (by omega) _)) (cq_ar hvi i.2)
        · rw [mul_zero]
          exact ciIntAt_zero
    have hZaux : ∀ (p : ι) (i : Fin c), IntAt P ((q : E) ^ (a + (c - (i.1 + 1)) * e) * Z t p.1.2 (Fin.natAdd n i)) := by
      intro p i
      show IntAt P (_ * Loc.xx1 y t (Pi.single p.1.2 1) (Fin.natAdd n i))
      rw [free_point_column_entry]
      split_ifs with hf
      · exact hA' _ ⟨(Fin.natAdd n i, p.1.2), hf⟩ i rfl rfl
      · exact cq_bd_int _ (hbase _ _ (hfreeS p))
    refine Finset.mem_filter.2 ⟨htV, fun p => ?_⟩
    rcases hrow p with ⟨v, hv⟩ | ⟨l0, hl0⟩
    · have hb : bnd p.1.1 = a + (c - (v.1 + 1)) * e := by
        show a + (c - cqLev n p.1.1.1) * e = _
        rw [hv, hlevA]
      rw [hb]
      exact hA' _ p v hv rfl
    · have hb : bnd p.1.1 = a + c * e := by
        show a + (c - cqLev n p.1.1.1) * e = _
        rw [hl0, hlevX, Nat.sub_zero]
      rw [hb]
      have hgX : ∀ l1 : Fin n, IntAt P ((q : E) ^ (a + c * e) * g (fun j => Z t p.1.2 (Fin.castAdd c j)) l1) := by
        intro l1
        let p1 : ι := ⟨(Fin.castAdd c l1, p.1.2), hXfree p l1⟩
        have e3 : g (fun j => Z t p.1.2 (Fin.castAdd c j)) l1 = T t p1 -
            ∑ i : Fin c, Z t p.1.2 (Fin.natAdd n i) * r (Loc.eN E (n + c) (n + i.1)) (Fin.castAdd c l1) := by
          rw [hTX t p1 l1 rfl]
          ring
        rw [e3]
        exact cq_bd_sub (cq_bd_mono (hTa p1) (by omega))
          (cq_bd_sum _ _ fun i _ => cq_bd_mono (cq_bd_mul (hZaux p i) (hre' i.1 (by omega) _)) (arithmetic_index_inequality i.2))
      have e4 : t p = g.symm (g (fun j => Z t p.1.2 (Fin.castAdd c j))) l0 := by
        rw [LinearEquiv.symm_apply_apply, ← hl0, hcol]
      rw [e4, residue_linearEquiv_apply_eq_sum g.symm]
      refine cq_bd_sum _ _ fun l1 _ => ?_
      have h2 := cq_bd_mul (cq_bd_int 0 (hgE' l1 l0)) (hgX l1)
      rwa [zero_add] at h2
  have hG_W : ∀ u ∈ V, G u ≠ 0 → u ∈ W := by
    intro u huV hG
    have hΨ : Ψ (Loc.xx1 y' u) ≠ 0 := fun h => hG (by show Ψ _ * _ = 0; rw [h, zero_mul])
    have hS := hsupp _ hΨ
    refine Finset.mem_filter.2 ⟨huV, fun p => ?_⟩
    have h1 := hS p.1.2 p.1.1
    rw [free_point_column_entry, dif_pos p.2] at h1
    exact cq_bd_mono h1 (by show a ≤ a + (c - cqLev n p.1.1.1) * e; omega)

  have hatN_add : ∀ (v w : Fin (n + c) → E) (i : ℕ), Loc.atN (v + w) i = Loc.atN v i + Loc.atN w i := by
    intro v w i
    unfold Loc.atN
    split_ifs
    · rfl
    · rw [add_zero]
  have hchA : ∀ X Y : (Fin (n' + (c + 1)) → E) →ₗ[E] (Fin (n + c) → E),
      Loc.chArg (n' := n') (c' := c + 1) (n := n) (c := c) (X + Y) =
        Loc.chArg (n' := n') (c' := c + 1) (n := n) (c := c) X + Loc.chArg (n' := n') (c' := c + 1) (n := n) (c := c) Y := by
    intro X Y
    unfold Loc.chArg
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.add_apply, hatN_add]
  have hchBd : ∀ (m : ℕ) (X : (Fin (n' + (c + 1)) → E) →ₗ[E] (Fin (n + c) → E)), (∀ s l, IntAt P ((q : E) ^ m * X (Pi.single s 1) l)) →
      IntAt P ((q : E) ^ m * Loc.chArg (n' := n') (c' := c + 1) (n := n) (c := c) X) := by
    intro m X hX
    unfold Loc.chArg
    refine cq_bd_sum _ _ fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [ocbS_eN_single (show n' + i + 1 < n' + (c + 1) by omega), ocbS_atN_of_lt _ (show n + i < n + c by omega)]
    exact hX _ _
  have hGσ : ∀ t ∈ W, G (σ t) = G (T t) := by
    intro t ht
    obtain ⟨-, htb⟩ := Finset.mem_filter.1 ht
    have hT := hTbd t htb
    have hd : ∀ p, IntAt P ((σ t p - T t p) / (q : E) ^ B) := fun p => by
      have h2 := (hρ _ (cq_bd_mono (hT p) (hbA _))).2
      have e1 : (σ t p - T t p) / (q : E) ^ B = -((T t p - ρ (T t p)) / (q : E) ^ B) := by
        show (ρ (T t p) - T t p) / (q : E) ^ B = _
        ring
      rw [e1]
      exact ciIntAt_neg h2
    let z := Loc.xx1 y' (σ t) - Loc.xx1 y' (T t)
    have hz : ∀ s l, z (Pi.single s 1) l =
        if hf : Loc.IsFree n' n c l.1 s.1 then σ t ⟨(l, s), hf⟩ - T t ⟨(l, s), hf⟩ else 0 := by
      intro s l
      show (Loc.xx1 y' (σ t) - Loc.xx1 y' (T t)) (Pi.single s 1) l = _
      rw [LinearMap.sub_apply, Pi.sub_apply, free_point_column_entry, free_point_column_entry]
      split_ifs
      · rfl
      · rw [sub_self]
    have hzB : ∀ s l, IntAt P (z (Pi.single s 1) l / (q : E) ^ B) := by
      intro s l
      rw [hz]
      split_ifs with hf
      · exact hd ⟨(l, s), hf⟩
      · rw [zero_div]
        exact ciIntAt_zero
    have hzb : ∀ s l, IntAt P (((q : E) ^ b)⁻¹ * z (Pi.single s 1) l) := by
      intro s l
      have e1 : ((q : E) ^ b)⁻¹ * z (Pi.single s 1) l = (q : E) ^ (B - b) * (z (Pi.single s 1) l / (q : E) ^ B) := by
        rw [show (q : E) ^ B = (q : E) ^ (B - b) * (q : E) ^ b by rw [← pow_add, Nat.sub_add_cancel hbB]]
        field_simp
      rw [e1]
      exact cq_bd_int _ (hzB s l)
    have hzI : ∀ s l, IntAt P (z (Pi.single s 1) l) := by
      intro s l
      have e1 : z (Pi.single s 1) l = (q : E) ^ B * (z (Pi.single s 1) l / (q : E) ^ B) := by
        field_simp
      rw [e1]
      exact cq_bd_int _ (hzB s l)
    have hxz : Loc.xx1 y' (σ t) = Loc.xx1 y' (T t) + z := by
      show _ = Loc.xx1 y' (T t) + (Loc.xx1 y' (σ t) - Loc.xx1 y' (T t))
      abel
    show Ψ (Loc.xx1 y' (σ t)) * psi (-Loc.chArg (n' := n') (c' := c + 1) (n := n) (c := c) (Loc.xx1 y' (σ t))) =
      Ψ (Loc.xx1 y' (T t)) * psi (-Loc.chArg (n' := n') (c' := c + 1) (n := n) (c := c) (Loc.xx1 y' (T t)))
    rw [hxz, hinv _ z hzb]
    by_cases h0 : Ψ (Loc.xx1 y' (T t)) = 0
    · rw [h0, zero_mul, zero_mul]
    · congr 1
      have hcz : IntAt P (Loc.chArg (n' := n') (c' := c + 1) (n := n) (c := c) z) := by
        have h1 := hchBd 0 z (fun s l => cq_bd_int 0 (hzI s l))
        rwa [pow_zero, one_mul] at h1
      have hcX := hchBd a _ (hsupp _ h0)
      rw [hchA, neg_add, hadd _ _ (by rw [mul_neg]; exact ciIntAt_neg (cq_bd_mono hcX haD)) (cq_bd_int D (ciIntAt_neg hcz)),
        hint _ (ciIntAt_neg hcz), mul_one]
  have hsum : ∑ t ∈ V, G (T t) = ∑ u ∈ V, G u :=
    cq_sum_perm V W (Finset.filter_subset _ _) T σ G hT_W hG_W hσW hinj hGσ

  have hn1Bd : IntAt P ((q : E) ^ e * Loc.n1Arg r) := by
    unfold Loc.n1Arg
    refine cq_bd_sum _ _ fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [ocbS_atN_of_lt _ (show n + i < n + c by omega)]
    exact hre' (i + 1) (by omega) _
  have hterm : ∀ t, Ψ (r.toLinearMap ∘ₗ Loc.xx1 y t) * psi (-Loc.chArg (n' := n') (c' := c + 1) (n := n) (c := c) (Loc.xx1 y t)) =
      psi (Loc.n1Arg r) * G (T t) := by
    intro t
    have e1 : Loc.chArg (n' := n') (c' := c + 1) (n := n) (c := c) (Loc.xx1 y t) =
        Loc.chArg (n' := n') (c' := c + 1) (n := n) (c := c) (Loc.xx1 y' (T t)) - Loc.n1Arg r := by
      rw [← hxx t, hch t]
      ring
    rw [e1, hxx t]
    show _ = psi (Loc.n1Arg r) * (Ψ (Loc.xx1 y' (T t)) * psi (-Loc.chArg (n' := n') (c' := c + 1) (n := n) (c := c) (Loc.xx1 y' (T t))))
    by_cases h0 : Ψ (Loc.xx1 y' (T t)) = 0
    · rw [h0, zero_mul, zero_mul, mul_zero]
    · have hcX := hchBd a _ (hsupp _ h0)
      rw [show -(Loc.chArg (n' := n') (c' := c + 1) (n := n) (c := c) (Loc.xx1 y' (T t)) - Loc.n1Arg r) =
          -Loc.chArg (n' := n') (c' := c + 1) (n := n) (c := c) (Loc.xx1 y' (T t)) + Loc.n1Arg r by ring,
        hadd _ _ (by rw [mul_neg]; exact ciIntAt_neg (cq_bd_mono hcX haD)) (cq_bd_mono hn1Bd heD)]
      ring
  unfold Loc.E1
  simp only []
  rw [Finset.sum_congr rfl (fun t _ => hterm t), ← Finset.mul_sum, hsum]
  ring
end Formalism.L2.Col
