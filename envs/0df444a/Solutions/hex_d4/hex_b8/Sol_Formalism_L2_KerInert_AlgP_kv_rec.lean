-- Prove2me | solution 1 for Formalism.L2.KerInert.AlgP.kv_rec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:51:43.999016+00:00
-- url     : https://prove2.me/submissions/16912cdd-ac41-44be-8128-d26461c39172

import Definitions.hex_e9.hex_79.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKlein
import Definitions.hex_2b.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKleinPf
import Theorems.hex_95.hex_f6.Thm_Formalism_L2_KerInert_AlgP_sg_val_ne
import Theorems.hex_88.hex_3d.Thm_Formalism_L2_KerInert_AlgP_dbl_rel
import Theorems.hex_11.hex_e6.Thm_Formalism_L2_KerInert_AlgP_step_rel
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_e1.hex_8f.Thm_Formalism_L2_KerInert_AlgP_pTorsAlg_of
import Theorems.hex_5c.hex_0f.Thm_Formalism_L2_PairingIndexBounds_Eq_S1
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_fc.hex_9e.Thm_Formalism_L2_Th1_F_Universal_IsU_congr
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
import Theorems.hex_dc.hex_81.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_Tmap_mk
import Theorems.hex_e9.hex_b3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_dHom_apply
import Theorems.hex_b1.hex_29.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_kerMap_coe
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
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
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
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.Tmap_mk
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.dHom_apply
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.kerMap_coe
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
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Classical
open scoped ComplexConjugate Topology
open Formalism.L2.KerInert.AlgP
open Formalism.L2.Th1.F
namespace Formalism.L2.KerInert.AlgP
theorem _root_.solution (L : PeriodPair) (hg2 : L.g₂ ∈ Formalism.MainNotions.TaylorLogMetric.Qbar) (hg3 : L.g₃ ∈ Formalism.MainNotions.TaylorLogMetric.Qbar) (Q : ℂ) (N : ℕ)
    (hN3 : 3 ≤ N) (hNQ : (N : ℂ) * Q ∈ L.lattice) (hmin : ∀ m : ℕ, 0 < m → m < N → (m : ℂ) * Q ∉ L.lattice) :
    ∀ m : ℕ, m + 3 ≤ N → ∀ j ∈ ({m + 1, m + 2} : Finset ℕ),
      ∃ a ∈ Formalism.MainNotions.TaylorLogMetric.Qbar, a ≠ 0 ∧
        opU L ((j : ℂ) * Q) (sgStar L) 0 = a * opU L Q (sgStar L) 0 ^ (j ^ 2) ∧
        ∃ b ∈ Formalism.MainNotions.TaylorLogMetric.Qbar, deriv (opU L ((j : ℂ) * Q) (sgStar L)) 0 = opU L ((j : ℂ) * Q) (sgStar L) 0 *
          ((j : ℂ) * (deriv (opU L Q (sgStar L)) 0 / opU L Q (sgStar L) 0) + b) := by
  have hQ : Q ∉ L.lattice := by simpa using hmin 1 one_pos (by omega)
  have hx : opU L Q (sgStar L) 0 ≠ 0 := sg_val_ne L hQ
  have hKne : ∀ j : ℕ, 0 < j → j < N → opU L ((j : ℂ) * Q) (sgStar L) 0 ≠ 0 := fun j h0 h1 =>
    sg_val_ne L (hmin j h0 h1)
  have hPT : ∀ j : ℕ, 0 < j → j < N →
      L.weierstrassP ((j : ℂ) * Q) ∈ Formalism.MainNotions.TaylorLogMetric.Qbar ∧ L.derivWeierstrassP ((j : ℂ) * Q) ∈ Formalism.MainNotions.TaylorLogMetric.Qbar := by
    intro j h0 h1
    refine pTorsAlg_of L hg2 hg3 _ ⟨N, by omega, ?_⟩ (hmin j h0 h1)
    rw [show (N : ℂ) * ((j : ℂ) * Q) = (j : ℂ) * ((N : ℂ) * Q) by ring, ← nsmul_eq_mul]
    exact nsmul_mem hNQ j
  have hPQ := hPT 1 one_pos (by omega)
  simp only [Nat.cast_one, one_mul] at hPQ

  have S1 : ∃ a ∈ Formalism.MainNotions.TaylorLogMetric.Qbar, a ≠ 0 ∧
      opU L (((1 : ℕ) : ℂ) * Q) (sgStar L) 0 = a * opU L Q (sgStar L) 0 ^ (1 ^ 2) ∧
      ∃ b ∈ Formalism.MainNotions.TaylorLogMetric.Qbar, deriv (opU L (((1 : ℕ) : ℂ) * Q) (sgStar L)) 0 = opU L (((1 : ℕ) : ℂ) * Q) (sgStar L) 0 *
        (((1 : ℕ) : ℂ) * (deriv (opU L Q (sgStar L)) 0 / opU L Q (sgStar L) 0) + b) := by
    refine ⟨1, one_mem _, one_ne_zero, by simp, 0, zero_mem _, ?_⟩
    simp only [Nat.cast_one, one_mul, add_zero]
    field_simp

  have S2 : ∃ a ∈ Formalism.MainNotions.TaylorLogMetric.Qbar, a ≠ 0 ∧
      opU L (((2 : ℕ) : ℂ) * Q) (sgStar L) 0 = a * opU L Q (sgStar L) 0 ^ (2 ^ 2) ∧
      ∃ b ∈ Formalism.MainNotions.TaylorLogMetric.Qbar, deriv (opU L (((2 : ℕ) : ℂ) * Q) (sgStar L)) 0 = opU L (((2 : ℕ) : ℂ) * Q) (sgStar L) 0 *
        (((2 : ℕ) : ℂ) * (deriv (opU L Q (sgStar L)) 0 / opU L Q (sgStar L) 0) + b) := by
    obtain ⟨d1, d2⟩ := dbl_rel L Q hQ
    have e : ((2 : ℕ) : ℂ) * Q = Q + Q := by push_cast; ring
    have hK2 := hKne 2 two_pos (by omega)
    rw [e] at hK2 ⊢
    have hp' : L.derivWeierstrassP Q ≠ 0 := by
      intro h0
      rw [d1, h0] at hK2
      simp at hK2
    refine ⟨-L.derivWeierstrassP Q, neg_mem hPQ.2, neg_ne_zero.2 hp', by rw [d1]; ring,
      ((6 * L.weierstrassP Q ^ 2 - L.g₂ / 2) / 2) / L.derivWeierstrassP Q, ?_, ?_⟩
    · have h6 : (6 : ℂ) ∈ Formalism.MainNotions.TaylorLogMetric.Qbar := by
        have := natCast_mem Formalism.MainNotions.TaylorLogMetric.Qbar 6
        simpa using this
      have h2' : (2 : ℂ) ∈ Formalism.MainNotions.TaylorLogMetric.Qbar := by
        have := natCast_mem Formalism.MainNotions.TaylorLogMetric.Qbar 2
        simpa using this
      exact div_mem (div_mem (sub_mem (mul_mem h6 (pow_mem hPQ.1 2)) (div_mem hg2 h2')) h2') hPQ.2
    · rw [d2, d1]
      field_simp
      ring
  intro m
  induction m with
  | zero =>
    intro _ j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact S1
    · exact S2
  | succ m ih =>
    intro hm j hj
    have ih' := ih (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact ih' (m + 2) (by simp)
    · show ∃ a ∈ Formalism.MainNotions.TaylorLogMetric.Qbar, a ≠ 0 ∧
        opU L (((m + 3 : ℕ) : ℂ) * Q) (sgStar L) 0 = a * opU L Q (sgStar L) 0 ^ ((m + 3) ^ 2) ∧
        ∃ b ∈ Formalism.MainNotions.TaylorLogMetric.Qbar, deriv (opU L (((m + 3 : ℕ) : ℂ) * Q) (sgStar L)) 0 =
          opU L (((m + 3 : ℕ) : ℂ) * Q) (sgStar L) 0 *
            (((m + 3 : ℕ) : ℂ) * (deriv (opU L Q (sgStar L)) 0 / opU L Q (sgStar L) 0) + b)
      obtain ⟨a1, ha1, ha1ne, hK1, b1, hb1, hD1⟩ := ih' (m + 1) (by simp)
      obtain ⟨a2, ha2, ha2ne, hK2, b2, hb2, hD2⟩ := ih' (m + 2) (by simp)
      obtain ⟨c0, c1⟩ := step_rel L Q m hQ (hmin (m + 2) (by omega) (by omega))
      have hK3ne := hKne (m + 3) (by omega) (by omega)
      have hK1ne := hKne (m + 1) (by omega) (by omega)
      obtain ⟨hpm, hqm⟩ := hPT (m + 2) (by omega) (by omega)
      set x := opU L Q (sgStar L) 0 with hxdef
      set y := deriv (opU L Q (sgStar L)) 0 with hydef
      set K1 := opU L (((m + 1 : ℕ) : ℂ) * Q) (sgStar L) 0 with hK1def
      set K2 := opU L (((m + 2 : ℕ) : ℂ) * Q) (sgStar L) 0 with hK2def
      set K3 := opU L (((m + 3 : ℕ) : ℂ) * Q) (sgStar L) 0 with hK3def
      set D1 := deriv (opU L (((m + 1 : ℕ) : ℂ) * Q) (sgStar L)) 0 with hD1def
      set D2 := deriv (opU L (((m + 2 : ℕ) : ℂ) * Q) (sgStar L)) 0 with hD2def
      set D3 := deriv (opU L (((m + 3 : ℕ) : ℂ) * Q) (sgStar L)) 0 with hD3def
      set p := L.weierstrassP Q - L.weierstrassP (((m + 2 : ℕ) : ℂ) * Q) with hpdef
      set q := L.derivWeierstrassP (((m + 2 : ℕ) : ℂ) * Q) with hqdef
      have hp : p ≠ 0 := by
        intro h0
        apply mul_ne_zero hK3ne hK1ne
        rw [c0, h0]
        ring
      have h2' : (2 : ℂ) ∈ Formalism.MainNotions.TaylorLogMetric.Qbar := by
        have := natCast_mem Formalism.MainNotions.TaylorLogMetric.Qbar 2
        simpa using this
      have hpQ : p ∈ Formalism.MainNotions.TaylorLogMetric.Qbar := sub_mem hPQ.1 hpm
      refine ⟨p * a2 ^ 2 * a1⁻¹, mul_mem (mul_mem hpQ (pow_mem ha2 2)) (inv_mem ha1),
        mul_ne_zero (mul_ne_zero hp (pow_ne_zero 2 ha2ne)) (inv_ne_zero ha1ne), ?_, 2 * b2 - b1 - q * p⁻¹,
        sub_mem (sub_mem (mul_mem h2' hb2) hb1) (mul_mem hqm (inv_mem hpQ)), ?_⟩
      · apply mul_right_cancel₀ hK1ne
        have hpow : x ^ ((m + 3) ^ 2) * x ^ ((m + 1) ^ 2) = x ^ 2 * (x ^ ((m + 2) ^ 2)) ^ 2 := by
          rw [← pow_mul, ← pow_add, ← pow_add]
          congr 1
          ring
        have hinv : a1⁻¹ * a1 = 1 := inv_mul_cancel₀ ha1ne
        rw [c0, hK2]
        conv_rhs => rw [hK1]
        linear_combination (-(p * a2 ^ 2)) * hpow - p * a2 ^ 2 * x ^ ((m + 3) ^ 2) * x ^ ((m + 1) ^ 2) * hinv
      · apply mul_right_cancel₀ hK1ne
        rw [hD1, hD2] at c1
        have hinvp : p⁻¹ * p = 1 := inv_mul_cancel₀ hp
        push_cast at c1 ⊢
        linear_combination c1 + (-2 * (((m : ℂ) + 2) * (y / x) + b2) + q * p⁻¹) * c0 + x ^ 2 * q * K2 ^ 2 * hinvp
end Formalism.L2.KerInert.AlgP
