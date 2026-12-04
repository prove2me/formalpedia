-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Bridge.bridge_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:25:19.618254+00:00
-- url     : https://prove2.me/submissions/2121be9a-8833-4a63-9c5a-7f3ef324b1bb

import Mathlib
import Definitions.hex_61.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierBase
import Definitions.hex_c7.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgePlace
import Theorems.hex_19.hex_30.Thm_Formalism_L2_SG_Pf_Bridge_isom
import Theorems.hex_d3.hex_ed.Thm_Formalism_L2_SG_Pf_Bridge_fixed_left
import Theorems.hex_1b.hex_44.Thm_Formalism_L2_SG_Pf_Bridge_wc_inv
import Theorems.hex_1e.hex_37.Thm_Formalism_L2_SG_Pf_Bridge_wc_fwd
import Theorems.hex_07.hex_99.Thm_Formalism_L2_SG_Pf_Bridge_herm_Q
import Theorems.hex_ff.hex_92.Thm_Formalism_L2_SG_Pf_Bridge_prW_Qi
import Theorems.hex_b2.hex_0b.Thm_Formalism_L2_SG_Pf_Bridge_lam_last
import Theorems.hex_ee.hex_0d.Thm_Formalism_L2_SG_Pf_Bridge_lam_ne
import Theorems.hex_ee.hex_4b.Thm_Formalism_L2_SG_Pf_Bridge_Q_fvec
import Theorems.hex_6b.hex_ce.Thm_Formalism_L2_SG_Pf_Bridge_Q_delta
import Theorems.hex_c6.hex_43.Thm_Formalism_L2_SG_Pf_Bridge_zhat_cs
import Theorems.hex_bc.hex_e4.Thm_Formalism_L2_SG_Pf_Bridge_adj_M
import Theorems.hex_11.hex_3b.Thm_Formalism_L2_SG_Pf_Bridge_fix_famSc
import Theorems.hex_f2.hex_f9.Thm_P2M_Formalism_L2_SG_Pf_Bridge_dl_top__4697b566bd9b
import Theorems.hex_26.hex_83.Thm_Formalism_L2_SG_Pf_Bridge_eN_ne_zero_and_eq_smul_of_unitary_column
import Theorems.hex_67.hex_10.Thm_Formalism_L2_SG_Pf_Bridge_sum_single_smul
import Theorems.hex_ee.hex_58.Thm_Formalism_L2_SG_Pf_Bridge_transport_matrix_maps_basis
import Theorems.hex_f9.hex_85.Thm_Formalism_L2_SG_Pf_Bridge_Qi_Q
import Theorems.hex_19.hex_65.Thm_Formalism_L2_SG_Pf_Bridge_wc_smul
import Theorems.hex_d0.hex_26.Thm_Formalism_L2_SG_Pf_Bridge_sum_Qi
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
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
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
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



set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Bridge
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
open Formalism.L2.SG.RealObj.InfCut
variable {n : ℕ} {ε : Fin n → Bool} {r k : ℕ} {F F' : PtRepPf.Fr ε r k}
  {Qm : Matrix (Fin n) (Fin (2 * r + k + 1)) ℂ} {Qim : Matrix (Fin (2 * r + k + 1)) (Fin n) ℂ} {c : Fin r → ℂ}
namespace Formalism.L2.SG.Pf.Bridge
theorem _root_.solution (hT : TrHyp F Qm Qim c) (hT' : TrHyp F' Qm Qim c) {sc : ℝ} (hsc : sc ≠ 0)
    {g gi H Hi H' H'i : Matrix (Fin n) (Fin n) ℂ} (hgi : g * gi = 1)
    (hH : Hᴴ * Formalism.REAL.Jm ε * H = Formalism.REAL.Jm ε) (hHi : H * Hi = 1) (hiH : Hi * H = 1)
    (hHe : ∀ a, H *ᵥ F.e a = F.e a) (hHf : ∀ a, H *ᵥ F.fd a = F.fd a) (hHz : H *ᵥ F.z = F.z)
    (hH' : H'ᴴ * Formalism.REAL.Jm ε * H' = Formalism.REAL.Jm ε) (hH'i : H' * H'i = 1) (hiH' : H'i * H' = 1)
    (hH'e : ∀ a, H' *ᵥ F'.e a = F'.e a) (hH'f : ∀ a, H' *ᵥ F'.fd a = F'.fd a) (hH'z : H' *ᵥ F'.z = F'.z)
    {i0 : Fin k}
    (hD : Formalism.L2.SG.RealObj.IsDFrame ε (famSc sc F.e F.z) (famSc sc F'.e F'.z) g gi F.wb F'.wb i0 i0
      (mW F H) (mW F' H'))
    {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]
    (Bs : Formalism.FourierDecayAlt.B.RealPlaceData k r Wp Wq) (hz : Bs.z = Qim *ᵥ F.z) (hz' : Bs.z' = Qim *ᵥ F'.z)
    (m₀ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (hm : ∀ i, (Qm * m₀ * Qim) *ᵥ F'.wb i = F.wb i) :
    Formalism.FourierDecayAlt.D.IsDFrame Bs (Qim *ᵥ F'.wb i0) m₀ (Qim * (Hi * g * H') * Qm) := by
  obtain ⟨hMu, hM'u, h1, h2, h3⟩ := hD
  set f := famSc sc F.e F.z with hf
  set f' := famSc sc F'.e F'.z with hf'
  set Z := Formalism.L2.SG.RealObj.Zhat ε f f' g with hZdef
  set M := mW F H with hMdef
  set M' := mW F' H' with hM'def
  set L := lam c sc with hLdef
  have hL0 : ∀ a, L a ≠ 0 := lam_ne hT hsc
  have hs0 : ∀ a, star (L a) ≠ 0 := fun a => star_ne_zero.mpr (hL0 a)
  have hLl : L (Fin.last r) = 1 := lam_last c sc
  have hHf_ : ∀ a, H *ᵥ f a = f a := fix_famSc F.e F.z hHe hHz sc
  have hH'f_ : ∀ b, H' *ᵥ f' b = f' b := fix_famSc F'.e F'.z hH'e hH'z sc
  have hAf' : ∀ b, (Hi * g * H') *ᵥ f' b = Hi *ᵥ (g *ᵥ f' b) := fun b => by
    rw [← Matrix.mulVec_mulVec, hH'f_ b, Matrix.mulVec_mulVec]
  have hZA : Formalism.L2.SG.RealObj.Zhat ε f f' (Hi * g * H') = Z := by
    ext a b
    show hJ ε (f a) ((Hi * g * H') *ᵥ f' b) = hJ ε (f a) (g *ᵥ f' b)
    rw [hAf', ← fixed_left hH (hHf_ a) (Hi *ᵥ (g *ᵥ f' b)), Matrix.mulVec_mulVec, hHi, Matrix.one_mulVec]
  have hZC : Formalism.QuantumDeterminants.Zhat k r Bs.z Bs.z' (Qim * (Hi * g * H') * Qm) =
      Matrix.diagonal (fun a => star (L a)) * Z * Matrix.diagonal L := by
    rw [hz, hz', zhat_cs hT hT' hsc, hZA]
  have hadj := adj_M (fun a => star (L a)) L hs0 hL0 Z
  set pL : ℂ := ∏ j, L j with hpL
  set pS : ℂ := ∏ j, star (L j) with hpS
  have hpLs : star pL = pS := by rw [hpL, hpS, star_prod]
  have hpSs : star pS = pL := by rw [hpL, hpS, star_prod]; simp
  have hdet : (Formalism.QuantumDeterminants.Zhat k r Bs.z Bs.z' (Qim * (Hi * g * H') * Qm)).det = pL * pS * Z.det := by
    rw [hZC, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
    ring
  have hDl : Formalism.L2.SG.RealObj.Dl Z (r + 1) = Z.det := dl_top' Z
  have hMM : star M * M = 1 := Matrix.mem_unitaryGroup_iff'.mp hMu
  have hMM' : star M' * M' = 1 := Matrix.mem_unitaryGroup_iff'.mp hM'u
  refine ⟨?_, ?_, ?_⟩
  ·
    set x' := Formalism.L2.SG.RealObj.xPr Z g f' with hx'
    have hcof : Qm *ᵥ Formalism.FourierDecayAlt.D.cofR Bs (Qim * (Hi * g * H') * Qm) = (pL * pS) • (Hi *ᵥ x') := by
      unfold Formalism.FourierDecayAlt.D.cofR
      rw [hZC, hadj, hz', Matrix.mulVec_sum, hx']
      unfold Formalism.L2.SG.RealObj.xPr
      rw [Matrix.mulVec_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.mulVec_smul, Q_delta hT, Q_fvec hT' hsc, Matrix.mulVec_smul, hAf', Matrix.mulVec_smul, smul_smul,
        smul_smul]
      congr 1
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, hLl, star_one, div_one]
      field_simp [hL0 b]
      ring
    obtain ⟨hne, hnn⟩ := eN_ne_zero_and_eq_smul_of_unitary_column hMu h1
    set nn := (Formalism.L2.SG.RealObj.Dl Z (r + 1))⁻¹ • wCoord ε F.wb x' with hnndef
    have hD0 : Z.det ≠ 0 := by
      intro h0
      apply hne
      rw [hnndef, hDl, h0, _root_.inv_zero, zero_smul]
      simp [eN]
    have hwc : wc F x' = Z.det • nn := by
      rw [hnndef, hDl, smul_smul, mul_inv_cancel₀ hD0, one_smul]
      rfl
    have hMnn : star M *ᵥ nn = (eN nn : ℂ) • (Pi.single i0 1 : Fin k → ℂ) := by
      conv_lhs => rw [hnn]
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
    have hcoord : wc F (Hi *ᵥ x') = (Z.det * (eN nn : ℂ)) • (Pi.single i0 1 : Fin k → ℂ) := by
      rw [wc_inv F hH hHi hHe hHf hHz, hwc, Matrix.mulVec_smul, ← Matrix.star_eq_conjTranspose, hMnn, smul_smul]
    refine ⟨eN nn, lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hne), ?_⟩
    rw [hdet, ← Qi_Q hT (Formalism.FourierDecayAlt.D.cofR Bs _), hcof, hz, prW_Qi hT, wc_smul, hcoord, smul_smul, sum_single_smul,
      transport_matrix_maps_basis hT hm, Matrix.mulVec_smul]
    congr 1
    ring
  ·
    set xu := Formalism.L2.SG.RealObj.xUn Z f with hxu
    have hAAi : (Hi * g * H') * (H'i * gi * H) = 1 := by
      calc (Hi * g * H') * (H'i * gi * H) = Hi * (g * ((H' * H'i) * (gi * H))) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hH'i, Matrix.one_mul, ← Matrix.mul_assoc g gi H, hgi, Matrix.one_mul, hiH]
    have hinv : (Qim * (Hi * g * H') * Qm)⁻¹ = Qim * (H'i * gi * H) * Qm := by
      apply Matrix.inv_eq_right_inv
      calc Qim * (Hi * g * H') * Qm * (Qim * (H'i * gi * H) * Qm)
          = Qim * ((Hi * g * H') * ((Qm * Qim) * ((H'i * gi * H) * Qm))) := by simp only [Matrix.mul_assoc]
        _ = 1 := by
          rw [hT.h2, Matrix.one_mul, ← Matrix.mul_assoc (Hi * g * H') (H'i * gi * H) Qm, hAAi, Matrix.one_mul, hT.h1]
    have hcofL : Qm *ᵥ Formalism.FourierDecayAlt.D.cofL Bs (Qim * (Hi * g * H') * Qm) = (pL * pS) • xu := by
      unfold Formalism.FourierDecayAlt.D.cofL
      rw [hZC, hadj, hz, Matrix.mulVec_sum, hxu]
      unfold Formalism.L2.SG.RealObj.xUn
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mulVec_smul, Q_fvec hT hsc, smul_smul, smul_smul]
      congr 1
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, hLl, div_one, map_mul, map_div₀, starRingEnd_apply,
        star_star, hpLs, hpSs]
      field_simp [hL0 a]
      ring
    have hHxu : H *ᵥ xu = xu := by
      rw [hxu]
      unfold Formalism.L2.SG.RealObj.xUn
      rw [Matrix.mulVec_sum]
      simp only [Matrix.mulVec_smul, hHf_]
    have hQdi : Qm *ᵥ ((Qim * (H'i * gi * H) * Qm) *ᵥ Formalism.FourierDecayAlt.D.cofL Bs (Qim * (Hi * g * H') * Qm)) =
        (pL * pS) • (H'i *ᵥ (gi *ᵥ xu)) := by
      rw [Q_delta hT, hcofL, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hHxu]
    obtain ⟨hne', hnn'⟩ := eN_ne_zero_and_eq_smul_of_unitary_column hM'u h2
    set nn' := (star (Formalism.L2.SG.RealObj.Dl Z (r + 1)))⁻¹ • wCoord ε F'.wb (gi *ᵥ xu) with hnndef'
    have hD0 : Z.det ≠ 0 := by
      intro h0
      apply hne'
      rw [hnndef', hDl, h0, star_zero, _root_.inv_zero, zero_smul]
      simp [eN]
    have hsD0 : star Z.det ≠ 0 := star_ne_zero.mpr hD0
    have hwc' : wc F' (gi *ᵥ xu) = star Z.det • nn' := by
      rw [hnndef', hDl, smul_smul, mul_inv_cancel₀ hsD0, one_smul]
      rfl
    have hMnn' : star M' *ᵥ nn' = (eN nn' : ℂ) • (Pi.single i0 1 : Fin k → ℂ) := by
      conv_lhs => rw [hnn']
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hMM', Matrix.one_mulVec]
    have hcoord' : wc F' (H'i *ᵥ (gi *ᵥ xu)) = (star Z.det * (eN nn' : ℂ)) • (Pi.single i0 1 : Fin k → ℂ) := by
      rw [wc_inv F' hH' hH'i hH'e hH'f hH'z, hwc', Matrix.mulVec_smul, ← Matrix.star_eq_conjTranspose, hMnn', smul_smul]
    refine ⟨eN nn', lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hne'), ?_⟩
    rw [hdet, hinv, ← Qi_Q hT ((Qim * (H'i * gi * H) * Qm) *ᵥ Formalism.FourierDecayAlt.D.cofL Bs (Qim * (Hi * g * H') * Qm)), hQdi,
      hz', prW_Qi hT', wc_smul, hcoord', smul_smul, sum_single_smul, Matrix.mulVec_smul]
    congr 1
    simp only [map_mul, starRingEnd_apply, hpLs, hpSs]
    ring
  ·
    intro u hu
    set y := Qm *ᵥ u with hy
    have hu' : u = Qim *ᵥ y := (Qi_Q hT u).symm
    have hfy : ∀ a, hJ ε (f a) y = 0 := fun a => by
      have := (hu a).1
      rw [herm_Q hT, hz, Q_fvec hT hsc, PtRepPf.hJ_smul_left] at this
      exact (mul_eq_zero.mp this).resolve_left (hs0 a)
    have hgy : ∀ b, hJ ε (g *ᵥ f' b) (H *ᵥ y) = 0 := fun b => by
      have := (hu b).2
      rw [herm_Q hT, hz', Q_delta hT, Q_fvec hT' hsc, Matrix.mulVec_smul, PtRepPf.hJ_smul_left, hAf'] at this
      have h0 := (mul_eq_zero.mp this).resolve_left (hs0 b)
      rw [← isom hH, Matrix.mulVec_mulVec, hHi, Matrix.one_mulVec] at h0
      exact h0
    have hfHy : ∀ a, hJ ε (f a) (H *ᵥ y) = 0 := fun a => by rw [fixed_left hH (hHf_ a), hfy a]
    have hR := h3 (H *ᵥ y) hfHy hgy
    have hWy : wc F (H *ᵥ y) = M *ᵥ wc F y := wc_fwd F hH hHi hiH hHe hHf hHz hMu y
    have e1 : M *ᵥ (star M' *ᵥ wc F' (gi *ᵥ (H *ᵥ y))) = M *ᵥ wc F y := by rw [← hWy]; exact hR
    have e2 : (star M * M) *ᵥ (star M' *ᵥ wc F' (gi *ᵥ (H *ᵥ y))) = (star M * M) *ᵥ wc F y := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e1]
    rw [hMM, Matrix.one_mulVec, Matrix.one_mulVec] at e2
    have hAi : (Qim * (Hi * g * H') * Qm)⁻¹ = Qim * (H'i * gi * H) * Qm := by
      apply Matrix.inv_eq_right_inv
      have hAAi : (Hi * g * H') * (H'i * gi * H) = 1 := by
        calc (Hi * g * H') * (H'i * gi * H) = Hi * (g * ((H' * H'i) * (gi * H))) := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hH'i, Matrix.one_mul, ← Matrix.mul_assoc g gi H, hgi, Matrix.one_mul, hiH]
      calc Qim * (Hi * g * H') * Qm * (Qim * (H'i * gi * H) * Qm)
          = Qim * ((Hi * g * H') * ((Qm * Qim) * ((H'i * gi * H) * Qm))) := by simp only [Matrix.mul_assoc]
        _ = 1 := by
          rw [hT.h2, Matrix.one_mul, ← Matrix.mul_assoc (Hi * g * H') (H'i * gi * H) Qm, hAAi, Matrix.one_mul, hT.h1]
    have hδy : (Qim * (H'i * gi * H) * Qm) *ᵥ (Qim *ᵥ y) = Qim *ᵥ (H'i *ᵥ (gi *ᵥ (H *ᵥ y))) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (Qim * (H'i * gi * H)) Qm Qim, hT.h2, Matrix.mul_one,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [hAi, hu', hδy, hz, hz', prW_Qi hT, prW_Qi hT', wc_inv F' hH' hH'i hH'e hH'f hH'z,
      ← Matrix.star_eq_conjTranspose, e2, sum_Qi F', Matrix.mulVec_sum, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, transport_matrix_maps_basis hT hm]
end Formalism.L2.SG.Pf.Bridge
