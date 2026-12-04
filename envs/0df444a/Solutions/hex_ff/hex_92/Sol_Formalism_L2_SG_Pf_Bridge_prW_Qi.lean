-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Bridge.prW_Qi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:12:06.277915+00:00
-- url     : https://prove2.me/submissions/4e2f735f-7a1b-4ac1-aac7-b1054fa6fed0

import Mathlib
import Definitions.hex_61.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierBase
import Definitions.hex_c7.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgePlace
import Theorems.hex_3d.hex_7a.Thm_Formalism_L2_SG_Pf_Bridge_trunc_add
import Theorems.hex_9e.hex_7c.Thm_Formalism_L2_SG_Pf_Bridge_trunc_smul
import Theorems.hex_81.hex_5b.Thm_Formalism_L2_SG_Pf_Bridge_trunc_sum
import Theorems.hex_ea.hex_32.Thm_Formalism_L2_SG_Pf_Bridge_trunc_inWb
import Theorems.hex_42.hex_88.Thm_Formalism_L2_SG_Pf_Bridge_trunc_eI
import Theorems.hex_23.hex_3e.Thm_Formalism_L2_SG_Pf_Bridge_trunc_esI
import Theorems.hex_07.hex_99.Thm_Formalism_L2_SG_Pf_Bridge_herm_Q
import Theorems.hex_01.hex_ef.Thm_Formalism_L2_SG_Pf_Bridge_Qi_e
import Theorems.hex_dc.hex_02.Thm_Formalism_L2_SG_Pf_Bridge_Qi_f
import Theorems.hex_02.hex_9b.Thm_P2M_Formalism_L2_SG_Pf_Bridge_inWb_Qi__4756c5abdef4
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_5a.hex_2b.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_Fr_fe
import Theorems.hex_40.hex_f0.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_Fr_pair
import Theorems.hex_99.hex_09.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_Fr_we
import Theorems.hex_8b.hex_7d.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_Fr_wf
import Theorems.hex_ff.hex_e5.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_Fr_wz
import Theorems.hex_a7.hex_c5.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_Fr_ze
import Theorems.hex_91.hex_92.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_Fr_zf
import Theorems.hex_1f.hex_d3.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_eq_zero_of_hJ
import Theorems.hex_27.hex_21.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_hJ_sub_right
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.ptEquiv_apply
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


section
noncomputable section
open Matrix MeasureTheory NumberField Formalism.BasicNotions
namespace Formalism.L2.SG.Pf.Bridge
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
open Formalism.L2.SG.RealObj.InfCut
section Frame
variable {n : ℕ} {ε : Fin n → Bool} {r k : ℕ} (F : PtRepPf.Fr ε r k)
private lemma hJ_sum_left' {ι : Type*} (s : Finset ι) (v : ι → Fin n → ℂ) (y : Fin n → ℂ) :
    hJ ε (∑ i ∈ s, v i) y = ∑ i ∈ s, hJ ε (v i) y := by
  simp only [PtRepPf.hJ_apply, Finset.sum_apply, star_sum, Finset.sum_mul]
  exact Finset.sum_comm
private lemma hJ_sum_right_root_lattice_thresholds {ι : Type*} (s : Finset ι) (x : Fin n → ℂ) (v : ι → Fin n → ℂ) :
    hJ ε x (∑ i ∈ s, v i) = ∑ i ∈ s, hJ ε x (v i) := by
  simp only [PtRepPf.hJ_apply, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm
private lemma hJ_sub_left_root_lattice_thresholds (x x' y : Fin n → ℂ) : hJ ε (x - x') y = hJ ε x y - hJ ε x' y := by
  simp only [PtRepPf.hJ_apply, Pi.sub_apply, star_sub, sub_mul, Finset.sum_sub_distrib]
private lemma eq_zero_of_hJ_frame_eq_zero (G : PtRepPf.Fr ε r k) (d : Fin n → ℂ) (he : ∀ a, hJ ε (G.e a) d = 0)
    (hf : ∀ a, hJ ε (G.fd a) d = 0) (hz : hJ ε G.z d = 0) (hw : ∀ i, hJ ε (G.wb i) d = 0) : d = 0 := by
  apply PtRepPf.eq_zero_of_hJ (ε := ε)
  intro x
  have hx'e : ∀ b, hJ ε (G.e b) (x - ∑ a, hJ ε (G.fd a) x • G.e a - ∑ a, hJ ε (G.e a) x • G.fd a) = 0 := by
    intro b
    rw [PtRepPf.hJ_sub_right, PtRepPf.hJ_sub_right, hJ_sum_right_root_lattice_thresholds, hJ_sum_right_root_lattice_thresholds]
    simp only [PtRepPf.hJ_smul_right, G.ee, G.ef, mul_zero, Finset.sum_const_zero, sub_zero, mul_ite, mul_one,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, sub_self]
  have h1 := G.pair _ d hx'e he
  simp only [hz, hw, mul_zero, zero_mul, Finset.sum_const_zero, add_zero] at h1
  have h2 : hJ ε x d = hJ ε (x - ∑ a, hJ ε (G.fd a) x • G.e a - ∑ a, hJ ε (G.e a) x • G.fd a) d := by
    rw [hJ_sub_left_root_lattice_thresholds, hJ_sub_left_root_lattice_thresholds, hJ_sum_left', hJ_sum_left']
    simp only [PtRepPf.hJ_smul_left, he, hf, mul_zero, Finset.sum_const_zero, sub_zero]
  rw [h2, h1]
end Frame
section Model
variable {n : ℕ} {ε : Fin n → Bool} {r k : ℕ} (F : PtRepPf.Fr ε r k)
  {Qm : Matrix (Fin n) (Fin (2 * r + k + 1)) ℂ} {Qim : Matrix (Fin (2 * r + k + 1)) (Fin n) ℂ}
variable {F} {c : Fin r → ℂ}
private lemma eq_frame_expansion_hJ (G : PtRepPf.Fr ε r k) (v : Fin n → ℂ) :
    v = ∑ a, hJ ε (G.fd a) v • G.e a + ∑ a, hJ ε (G.e a) v • G.fd a + (-(G.T : ℂ)⁻¹ * hJ ε G.z v) • G.z +
      ∑ i, hJ ε (G.wb i) v • G.wb i := by
  have hT0 : (G.T : ℂ) ≠ 0 := by exact_mod_cast G.T_pos.ne'
  have fe : ∀ a b, hJ ε (G.fd b) (G.e a) = if a = b then 1 else 0 := by
    intro a b
    rw [← PtRepPf.hJ_conj, G.ef]
    split_ifs <;> simp
  have ze : ∀ a, hJ ε G.z (G.e a) = 0 := by
    intro a
    rw [← PtRepPf.hJ_conj, G.ez, star_zero]
  have zf : ∀ a, hJ ε G.z (G.fd a) = 0 := by
    intro a
    rw [← PtRepPf.hJ_conj, G.fz, star_zero]
  have we : ∀ i a, hJ ε (G.wb i) (G.e a) = 0 := by
    intro i a
    rw [← PtRepPf.hJ_conj, G.ew, star_zero]
  have wf : ∀ i a, hJ ε (G.wb i) (G.fd a) = 0 := by
    intro i a
    rw [← PtRepPf.hJ_conj, G.fw, star_zero]
  have wz : ∀ i, hJ ε (G.wb i) G.z = 0 := by
    intro i
    rw [← PtRepPf.hJ_conj, G.zw, star_zero]
  rw [← sub_eq_zero]
  apply eq_zero_of_hJ_frame_eq_zero G
  · intro b
    simp only [PtRepPf.hJ_sub_right, PtRepPf.hJ_add_right, hJ_sum_right_root_lattice_thresholds, PtRepPf.hJ_smul_right, G.ee, G.ef,
      G.ez, G.ew, mul_zero, Finset.sum_const_zero, zero_add, add_zero, mul_ite, mul_one, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, sub_self]
  · intro b
    simp only [PtRepPf.hJ_sub_right, PtRepPf.hJ_add_right, hJ_sum_right_root_lattice_thresholds, PtRepPf.hJ_smul_right, fe, G.ff,
      G.fz, G.fw, mul_zero, Finset.sum_const_zero, zero_add, add_zero, mul_ite, mul_one, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, sub_self]
  · simp only [PtRepPf.hJ_sub_right, PtRepPf.hJ_add_right, hJ_sum_right_root_lattice_thresholds, PtRepPf.hJ_smul_right, ze, zf,
      G.zz, G.zw, mul_zero, Finset.sum_const_zero, zero_add, add_zero]
    linear_combination (-(hJ ε G.z v)) * inv_mul_cancel₀ hT0
  · intro l
    simp only [PtRepPf.hJ_sub_right, PtRepPf.hJ_add_right, hJ_sum_right_root_lattice_thresholds, PtRepPf.hJ_smul_right, we, wf,
      wz, G.ww, mul_zero, Finset.sum_const_zero, zero_add, add_zero, mul_ite, mul_one, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, sub_self]
end Model
section Cof
variable {n : ℕ} {ε : Fin n → Bool} {r k : ℕ} {F F' : PtRepPf.Fr ε r k}
  {Qm : Matrix (Fin n) (Fin (2 * r + k + 1)) ℂ} {Qim : Matrix (Fin (2 * r + k + 1)) (Fin n) ℂ} {c : Fin r → ℂ}
end Cof
section Place
variable {n : ℕ} {ε : Fin n → Bool} {r k : ℕ} {F F' : PtRepPf.Fr ε r k}
  {Qm : Matrix (Fin n) (Fin (2 * r + k + 1)) ℂ} {Qim : Matrix (Fin (2 * r + k + 1)) (Fin n) ℂ} {c : Fin r → ℂ}
end Place
section Main
variable {n : ℕ} {ε : Fin n → Bool} {r k : ℕ} {F F' : PtRepPf.Fr ε r k}
  {Qm : Matrix (Fin n) (Fin (2 * r + k + 1)) ℂ} {Qim : Matrix (Fin (2 * r + k + 1)) (Fin n) ℂ} {c : Fin r → ℂ}
end Main
end Formalism.L2.SG.Pf.Bridge
end
end

set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Bridge
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
open Formalism.L2.SG.RealObj.InfCut
variable {n : ℕ} {ε : Fin n → Bool} {r k : ℕ} (F : PtRepPf.Fr ε r k)
  {Qm : Matrix (Fin n) (Fin (2 * r + k + 1)) ℂ} {Qim : Matrix (Fin (2 * r + k + 1)) (Fin n) ℂ}
variable {F} {c : Fin r → ℂ}
namespace Formalism.L2.SG.Pf.Bridge
theorem _root_.solution (hT : TrHyp F Qm Qim c) (w : Fin n → ℂ) :
    Formalism.FourierDecayAlt.D.prW k r (Qim *ᵥ F.z) (Qim *ᵥ w) = Qim *ᵥ ∑ i, wc F w i • F.wb i := by
  have hz0 : trunc (Qim *ᵥ F.z) = Qim *ᵥ F.z := trunc_inWb (inWb_Qi' hT _ F.ez F.fz)
  have hwi : ∀ i, trunc (Qim *ᵥ F.wb i) = Qim *ᵥ F.wb i :=
    fun i => trunc_inWb (inWb_Qi' hT _ (fun a => F.ew a i) (fun a => F.fw a i))
  have hvb : trunc (Qim *ᵥ w) = (-(F.T : ℂ)⁻¹ * hJ ε F.z w) • (Qim *ᵥ F.z) + Qim *ᵥ ∑ i, wc F w i • F.wb i := by
    conv_lhs => rw [eq_frame_expansion_hJ F w]
    simp only [Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_smul, trunc_add, trunc_sum, trunc_smul,
      Qi_e hT, Qi_f hT, trunc_eI, trunc_esI, smul_zero, Finset.sum_const_zero, zero_add, hz0, hwi, wc]
  show trunc (Qim *ᵥ w) - (Formalism.QuantumDeterminants.herm (Formalism.QuantumDeterminants.Hpk k r) (trunc (Qim *ᵥ w)) (Qim *ᵥ F.z) /
    Formalism.QuantumDeterminants.herm (Formalism.QuantumDeterminants.Hpk k r) (Qim *ᵥ F.z) (Qim *ᵥ F.z)) • (Qim *ᵥ F.z) = _
  rw [hvb, herm_Q hT, herm_Q hT]
  have hQQ : Qm *ᵥ (Qim *ᵥ F.z) = F.z := by rw [Matrix.mulVec_mulVec, hT.h2, Matrix.one_mulVec]
  have hQW : Qm *ᵥ (Qim *ᵥ ∑ i, wc F w i • F.wb i) = ∑ i, wc F w i • F.wb i := by
    rw [Matrix.mulVec_mulVec, hT.h2, Matrix.one_mulVec]
  have hzW : hJ ε F.z (∑ i, wc F w i • F.wb i) = 0 := by
    rw [hJ_sum_right_root_lattice_thresholds]
    simp [PtRepPf.hJ_smul_right, F.zw]
  have hT0 : (F.T : ℂ) ≠ 0 := by exact_mod_cast F.T_pos.ne'
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, hQQ, hQW, PtRepPf.hJ_add_right, PtRepPf.hJ_smul_right, hzW, F.zz,
    add_zero, mul_div_assoc, div_self (neg_ne_zero.mpr hT0), mul_one, add_sub_cancel_left]
end Formalism.L2.SG.Pf.Bridge
