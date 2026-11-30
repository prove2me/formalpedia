-- Prove2me | solution 1 for GlobalTheory.ArcCM.Room.room_four
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:43:25.836499+00:00
-- url     : https://prove2.me/submissions/97c99564-7915-4600-99f8-228c17536207

import Mathlib
import Definitions.hex_25.hex_64.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CarchAt
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_32.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsBoundedByPowerOfAtLeastTwoInvD4ep0
import Definitions.hex_83.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LogLeSelf
import Definitions.hex_8a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPolynomialBoundRunConstantsDegreeFour
import Theorems.hex_00.hex_00.Thm_GlobalTheory_SplitConst_constants_bounded_four
import Theorems.hex_dc.hex_b9.Thm_Formalism_BasicNotions_logdE_eq_rd
import Theorems.hex_70.hex_9e.Thm_Formalism_BasicNotions_rdE_pos_le
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_6b.hex_cb.Thm_Formalism_FrobeniusOrbits_Galois_finrank_cmField
import Theorems.hex_cc.hex_c9.Thm_Formalism_FrobeniusOrbits_finrank_cmField
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ba.hex_17.Thm_Formalism_HC_HostAx_finrank_cmField
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_88.hex_c7.Thm_Formalism_MainNotions_WeightFamilies_Wt_one_le_size
import Theorems.hex_56.hex_30.Thm_GlobalTheory_ArcCM_Room_assemble
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_45.hex_bf.Thm_P2M_GlobalTheory_ArcCM_Room_log_le_self__4db05064c1ca
import Theorems.hex_64.hex_b9.Thm_P2M_GlobalTheory_GtAn__y_apply_0bf7c0e9446a
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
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
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] P2M_GlobalTheory_GtAn__y_apply_0bf7c0e9446a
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
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.Pj.QAt Formalism.MainNotions Formalism.BasicNotions Formalism.L2.LamCM GlobalTheory.ArcCM
open GlobalTheory GlobalTheory.ArcCM GlobalTheory.ArcCM.Room
set_option maxHeartbeats 1000000
namespace GlobalTheory.ArcCM.Room
theorem _root_.solution : ∃ C₀ : ℝ → ℝ → ℝ → ℝ, (∀ a b c, 0 ≤ C₀ a b c) ∧ ∀ (D : D7) (large₂ : SizeData₂ D) (j : ℕ) (ka : WeightFamilies.Wt D j) (CA CR Ck Tt cc : ℝ), WeightAlgebra.ParA large₂ CA → Real.log (Ideal.absNorm D.host.ccK) ≤ large₂.sc.L → InR D j → j < D.R.m → 3 ≤ D.R.r → 0 ≤ CR → ka.size ≤ Ck * (D.R.k : ℝ) * (D.R.f : ℝ) * large₂.sc.b → 0 < Tt → 0 < cc → Tt * cc ≤ 1 → 1 ≤ zBase large₂ ∧ RoomAt large₂ j ka CR Tt cc (C₀ CA CR Ck) 4 := by
  set C : ℝ := 200 with hCdef
  set A : ℝ := 4 with hAdef
  have hC : 0 ≤ C := by norm_num [hCdef]
  have hA : 1 ≤ A := by norm_num [hAdef]
  have H := GlobalTheory.SplitConst.constants_bounded_four
  rw [← hCdef, ← hAdef] at H
  refine ⟨fun a b c => 17 + 2 * (20 + |a| + |b| * |a| + |c|) + C * (20 + |a| + |b| * |a| + |c|) ^ A,
    fun a b c => by positivity, ?_⟩
  intro D large₂ j ka CA CR Ck Tt cc hpar hNC hj hjm hr3 hCR hka hT hcc hTc
  obtain ⟨-, -, hdE, -, hg, -, hOm, -, -, -⟩ := hpar
  have : IsCMField D.host.E := D.host.isCMField_hostE
  set K : ℝ := 20 + |CA| + |CR| * |CA| + |Ck| with hKdef
  have ha0 := abs_nonneg CA
  have hb0 := abs_nonneg CR
  have hc0 := abs_nonneg Ck
  have hab0 : 0 ≤ |CR| * |CA| := mul_nonneg hb0 ha0
  have hK : 20 ≤ K := by rw [hKdef]; linarith
  have hL1 : 1 ≤ large₂.sc.L := Real.one_le_rpow large₂.sc.one_lt_alt.le large₂.sc.eps_pos.le
  have hfN : 1 ≤ D.R.f := by
    unfold Ranks.f Ranks.n
    have := And.intro (Nat.one_le_two_pow (n := D.R.e)) (show 0 < D.R.ord by positivity)
    omega
  have hf1 : (1 : ℝ) ≤ D.R.f := by exact_mod_cast hfN
  have hr1 : (1 : ℝ) ≤ D.R.r := by exact_mod_cast (by omega : 1 ≤ D.R.r)
  have hm2 := D.R.two_le_m
  have hmk := D.R.m_add_three_le_k
  have hkr : (D.R.k : ℝ) ≤ D.R.r := by
    have : D.R.k ≤ D.R.r := by unfold Ranks.r; omega
    exact_mod_cast this
  have hp1 : 1 ≤ (D.R.sigW j).2 := by unfold Ranks.sigW; simp only; omega
  have hpr : (D.R.sigW j).2 ≤ D.R.r := by unfold Ranks.sigW Ranks.r; simp only; omega
  set z : ℝ := zBase large₂ with hz
  have hzdef : z = (D.R.f : ℝ) * D.R.r * large₂.sc.L := rfl
  have hfr1 : (1 : ℝ) ≤ (D.R.f : ℝ) * D.R.r := one_le_mul_of_one_le_of_one_le hf1 hr1
  have hfrz : (D.R.f : ℝ) * D.R.r ≤ z := le_mul_of_one_le_right (by linarith) hL1
  have hLz : large₂.sc.L ≤ z := le_mul_of_one_le_left (by linarith) hfr1
  have hz1 : 1 ≤ z := by linarith
  have hfz : (D.R.f : ℝ) ≤ z := (le_mul_of_one_le_right (by linarith) hr1).trans hfrz
  have hrz : (D.R.r : ℝ) ≤ z := (le_mul_of_one_le_left (by linarith) hf1).trans hfrz
  have hzK : 20 * z ≤ K * z := mul_le_mul_of_nonneg_right hK (by linarith)
  have hKz : K * z = 20 * z + |CA| * z + |CR| * |CA| * z + |Ck| * z := by rw [hKdef]; ring
  have haz : 0 ≤ |CA| * z := by positivity
  have habz : 0 ≤ |CR| * |CA| * z := by positivity
  have hcz : 0 ≤ |Ck| * z := by positivity
  have hd : Real.log |((discr D.host.E : ℤ) : ℝ)| ≤ |CA| * z := by
    refine hdE.trans ?_
    rw [← hzdef]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have hd1 : (1 : ℝ) ≤ |((discr D.host.E : ℤ) : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero D.host.E)
    exact_mod_cast this
  have hd0 : 0 ≤ Real.log |((discr D.host.E : ℤ) : ℝ)| := Real.log_nonneg hd1
  have hrd0 : 0 < D.host.rdE := (rdE_pos_le D).1
  have hrd : Real.log D.host.rdE ≤ |CA| * z := by
    have h1 := logdE_eq_rd D
    have h2 : logdE D = Real.log |((discr D.host.E : ℤ) : ℝ)| := rfl
    rw [h2] at h1
    have h3 : 0 ≤ Real.log D.host.rdE := by
      exact nonneg_of_mul_nonneg_right (h1 ▸ hd0) (by linarith)
    exact (le_mul_of_one_le_left h3 (by linarith)).trans (h1 ▸ hd)
  have hfdeg : fdeg D.host.E = D.R.f := by
    unfold fdeg
    rw [D.host.finrank_cmField]
    unfold Ranks.f Ranks.n
    omega
  have hg0 := (D.host.g_prime 0).one_le
  have hg1 := (D.host.g_prime 1).one_le
  have hlg : Real.log ((D.host.g 0 * D.host.g 1 : ℕ) : ℝ) ≤ K * z := by
    have e0 : ((D.host.g 0 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : D.host.g 0 ≠ 0)
    have e1 : ((D.host.g 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : D.host.g 1 ≠ 0)
    rw [Nat.cast_mul, Real.log_mul e0 e1]
    have := hg 0
    have := hg 1
    linarith
  have hNA : (((discr D.host.E).natAbs : ℕ) : ℝ) = |((discr D.host.E : ℤ) : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hNA1 : 1 ≤ (discr D.host.E).natAbs := Int.natAbs_pos.2 (discr_ne_zero D.host.E)
  have hNC1 : 1 ≤ Ideal.absNorm D.host.ccK :=
    Nat.one_le_iff_ne_zero.2 (fun h => D.host.ccK_ne_bot (Ideal.absNorm_eq_zero_iff.1 h))
  have hρ1 : (1 : ℝ) ≤ WeightFamilies.rho D j := by exact_mod_cast hp1
  have hρr : (WeightFamilies.rho D j : ℝ) ≤ D.R.r := by exact_mod_cast hpr
  have hdP : (WeightFamilies.dP D j : ℝ) = 2 * D.R.f * WeightFamilies.rho D j := by unfold WeightFamilies.dP; push_cast; ring
  have hdP1 : (1 : ℝ) ≤ WeightFamilies.dP D j := by
    rw [hdP]; exact one_le_mul_of_one_le_of_one_le (by linarith) hρ1
  have hdPz : (WeightFamilies.dP D j : ℝ) ≤ 2 * z := by
    have := mul_le_mul_of_nonneg_left hρr (by linarith : (0 : ℝ) ≤ D.R.f)
    rw [hdP]; linarith
  have hRR : 0 < WeightFamilies.RRv D CR := Real.rpow_pos_of_pos hrd0 _
  have hc1 : 0 < WeightFamilies.c1 D CR Tt cc j := by unfold WeightFamilies.c1; positivity
  have hlc : Real.log (WeightFamilies.c1 D CR Tt cc j) ≤ K * z := by
    have h1 : WeightFamilies.c1 D CR Tt cc j ≤ WeightFamilies.RRv D CR * (WeightFamilies.dP D j : ℝ) ^ 2 * (WeightFamilies.rho D j : ℝ) := by
      have h0 : 0 < WeightFamilies.RRv D CR * (WeightFamilies.dP D j : ℝ) ^ 2 * (WeightFamilies.rho D j : ℝ) := by positivity
      have : WeightFamilies.c1 D CR Tt cc j =
          (WeightFamilies.RRv D CR * (WeightFamilies.dP D j : ℝ) ^ 2 * (WeightFamilies.rho D j : ℝ)) * (Tt * cc) / 2 := by
        unfold WeightFamilies.c1; ring
      rw [this]
      have := mul_le_of_le_one_right h0.le hTc
      linarith
    refine (Real.log_le_log hc1 h1).trans ?_
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have h2 : Real.log (WeightFamilies.RRv D CR) = CR * Real.log D.host.rdE := Real.log_rpow hrd0 _
    have h3 : CR * Real.log D.host.rdE ≤ |CR| * |CA| * z := by
      rw [abs_of_nonneg hCR, mul_assoc]
      exact mul_le_mul_of_nonneg_left hrd hCR
    have h4 := log_le_self' (by linarith : (0 : ℝ) ≤ WeightFamilies.dP D j)
    have h5 := log_le_self' (by linarith : (0 : ℝ) ≤ WeightFamilies.rho D j)
    push_cast
    linarith
  have hs1 := ka.one_le_size
  have hlw : Real.log (ka.size + D.R.r) ≤ K * z := by
    have hb1 : 1 ≤ large₂.sc.b := Real.one_le_exp (by linarith)
    have h1 : Ck * (D.R.k : ℝ) * (D.R.f : ℝ) ≤ |Ck| * z := by
      rw [mul_assoc]
      refine mul_le_mul (le_abs_self _) ?_ (by positivity) hc0
      have := mul_le_mul_of_nonneg_right hkr (by linarith : (0 : ℝ) ≤ D.R.f)
      linarith
    have h2 : ka.size ≤ |Ck| * z * large₂.sc.b := hka.trans (mul_le_mul_of_nonneg_right h1 (by linarith))
    have h3 : ka.size + D.R.r ≤ (|Ck| * z + z) * large₂.sc.b := by
      have := le_mul_of_one_le_right (by linarith : (0 : ℝ) ≤ z) hb1
      linarith
    refine (Real.log_le_log (by linarith) h3).trans ?_
    rw [Real.log_mul (by positivity) (by positivity)]
    have h4 : Real.log large₂.sc.b = large₂.sc.L := Real.log_exp _
    have h5 := log_le_self' (by linarith : (0 : ℝ) ≤ |Ck| * z + z)
    linarith
  obtain ⟨hn, hLa⟩ := H D.host.E D.R.r (D.R.sigW j).2 (D.host.g 0 * D.host.g 1) (discr D.host.E).natAbs
    (Ideal.absNorm D.host.ccK) (WeightFamilies.c1 D CR Tt cc j) (ka.size + D.R.r) (K * z) hr3 hp1 hpr
    (Nat.mul_pos hg0 hg1) hNA1 hNC1 hc1 (by linarith) (by linarith) (by rw [hfdeg]; linarith) (by linarith)
    (by unfold dE; linarith) hlg (by rw [hNA]; linarith) (by linarith) hlc hlw
  rw [Real.mul_rpow (by linarith) (by linarith), ← mul_assoc] at hn hLa
  have hP : z ≤ z ^ A := by
    have := Real.rpow_le_rpow_of_exponent_le hz1 hA
    rwa [Real.rpow_one] at this
  have hmax : Real.log (max 1 (WeightFamilies.c1 D CR Tt cc j)) ≤ K * z := by
    rcases max_choice 1 (WeightFamilies.c1 D CR Tt cc j) with h | h <;> rw [h]
    · rw [Real.log_one]; linarith
    · exact hlc
  have ho : |large₂.logOm| ≤ K * z := by
    have : CA * large₂.sc.L ≤ |CA| * z := mul_le_mul (le_abs_self _) hLz (by linarith) ha0
    linarith
  have hR : Real.log (D.R.r : ℝ) ≤ z := (log_le_self' (by linarith)).trans hrz
  refine ⟨hz1, ?_⟩
  exact assemble K (C * K ^ A) (z ^ A) z ka.size _ _ (Real.log D.host.rdE) _ _ _ _ hz1 hP (by linarith)
    (by positivity) hs1 hmax hLa (by linarith) hR ho (by linarith) hn
end GlobalTheory.ArcCM.Room
