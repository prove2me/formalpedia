-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.FL.frame_locality_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:50:34.931986+00:00
-- url     : https://prove2.me/submissions/71696c7f-0e27-43a5-98b8-0e93dae15048

import Definitions.hex_83.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoCut
import Definitions.hex_38.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKapNrmW
import Definitions.hex_52.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomAtGq
import Definitions.hex_cd.hex_8d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoFrameLoc
import Theorems.hex_07.hex_e1.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_PRhoCut_FL_inWb_smul
import Theorems.hex_6a.hex_c0.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_PRhoCut_FL_prWv_inW
import Theorems.hex_9e.hex_7a.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_PRhoCut_FL_herm_cdAt
import Theorems.hex_a7.hex_7f.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_PRhoCut_FL_prWv_contDiff
import Theorems.hex_ce.hex_d6.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_PRhoCut_FL_uu_facts
import Theorems.hex_b2.hex_50.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_PRhoCut_FL_frame_cast
import Theorems.hex_14.hex_fe.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_PRhoCut_FL_frame_at
import Theorems.hex_b9.hex_52.Thm_Formalism_FourierDecayAlt_P5_HerB_inWb_smul
import Theorems.hex_18.hex_04.Thm_Formalism_FourierDecayAlt_P_A6x8_Near_mul
import Theorems.hex_10.hex_1d.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_mul
import Theorems.hex_f9.hex_1a.Thm_Formalism_FourierDecayAlt_P_B2x6_herm_self_real
import Theorems.hex_2c.hex_26.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_add
import Theorems.hex_3c.hex_c9.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_add
import Theorems.hex_67.hex_e8.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_smul
import Theorems.hex_c1.hex_6a.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_herm_self_real
import Theorems.hex_03.hex_4d.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_inWb_smul
import Theorems.hex_e8.hex_6a.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_add
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_93.hex_f7.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_inv
import Theorems.hex_df.hex_a2.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mul
import Theorems.hex_08.hex_21.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_neg
import Theorems.hex_6d.hex_12.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_smul
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_a8.hex_67.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_add
import Theorems.hex_28.hex_b6.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_mul
import Theorems.hex_8a.hex_08.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_MemM_add
import Theorems.hex_f8.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_mul
import Theorems.hex_cf.hex_30.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_add
import Theorems.hex_a3.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_mul
import Theorems.hex_b8.hex_ce.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_neg
import Theorems.hex_1f.hex_08.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPolyS_add
import Theorems.hex_a3.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_mul
import Theorems.hex_26.hex_47.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_neg
import Theorems.hex_b0.hex_af.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_smul
import Theorems.hex_bb.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_mul
import Theorems.hex_67.hex_15.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Bdd_neg
import Theorems.hex_92.hex_f5.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_neg
import Theorems.hex_94.hex_dc.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_smul
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_65.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_add
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_25.hex_62.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_neg
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_0d.hex_25.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_add
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_a9.hex_c2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_neg
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_30.hex_55.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_inWb_smul
import Theorems.hex_b2.hex_ac.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_add
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_b6.hex_bc.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_smul
import Theorems.hex_9d.hex_96.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_add
import Theorems.hex_a2.hex_b2.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_neg
import Theorems.hex_e0.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_add
import Theorems.hex_c8.hex_9c.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_mul
import Theorems.hex_8f.hex_e0.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_neg
import Theorems.hex_e2.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_smul
import Theorems.hex_c5.hex_9e.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul
import Theorems.hex_62.hex_78.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_neg
import Theorems.hex_44.hex_c5.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul
import Theorems.hex_6d.hex_66.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_neg
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_74.hex_59.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_neg
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_8e.hex_86.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_neg
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul
import Theorems.hex_ec.hex_47.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_inv
import Theorems.hex_42.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx5_Rep_mul
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_81.hex_78.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_add
import Theorems.hex_ad.hex_82.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_neg
import Theorems.hex_6d.hex_a2.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_smul
import Theorems.hex_60.hex_43.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_add
import Theorems.hex_96.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_neg
import Theorems.hex_43.hex_49.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_add
import Theorems.hex_35.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_mul
import Theorems.hex_99.hex_7a.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_neg
import Theorems.hex_5f.hex_1e.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_smul
import Theorems.hex_3b.hex_f0.Thm_Formalism_FourierDecayAlt_P_Qx7_LD_mul
import Theorems.hex_ff.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_add
import Theorems.hex_37.hex_a1.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_add
import Theorems.hex_36.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_add
import Theorems.hex_46.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_smul
import Theorems.hex_78.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_neg
import Theorems.hex_ed.hex_1e.Thm_Formalism_FourierDecayAlt_P_Qx8_inWb_smul
import Theorems.hex_e0.hex_d0.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_add
import Theorems.hex_87.hex_a3.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_inv
import Theorems.hex_bc.hex_ca.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_neg
import Theorems.hex_26.hex_2f.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_self_real
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul
import Theorems.hex_80.hex_89.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_hsq
import Theorems.hex_43.hex_5a.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_inv
import Theorems.hex_b9.hex_8d.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_smul
import Theorems.hex_f9.hex_21.Thm_Formalism_FourierDecayAlt_P_exists_frame_two
import Theorems.hex_a5.hex_f4.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hsq
import Theorems.hex_53.hex_e1.Thm_P2M_Formalism_FourierDecayAlt_P_Qx8_herm_smul_left__bcf36eb50b87
import Theorems.hex_5b.hex_91.Thm_P2M_Formalism_FourierDecayAlt_P_Qx8_herm_smul_right__34189a3fdce0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Filter Topology
open scoped Matrix ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.FL
open Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.FL
theorem _root_.solution : FrameLoc := by
  intro k r z hk hz hT a₀ ha₀
  have hconj : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (starRingEnd ℂ) := Complex.conjCLE.contDiff
  set b : (Fin (2 * r + k + 1) → ℂ) → (Fin (2 * r + k + 1) → ℂ) := fun a => SSn.prWv k r z a with hbdef
  have hbW : ∀ a, InW k r z (b a) := fun a => prWv_inW hz hT a
  have hbc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b := prWv_contDiff z
  set N₀ : ℝ := (herm (Hpk k r) (b a₀) (b a₀)).re with hN₀def
  have hN₀ : 0 < N₀ := ha₀
  have hq : 0 < Real.sqrt N₀ := Real.sqrt_pos.2 hN₀
  set e₀ : Fin (2 * r + k + 1) → ℂ := (((Real.sqrt N₀)⁻¹ : ℝ) : ℂ) • b a₀ with he₀def
  have he₀W : InW k r z e₀ :=
    ⟨inWb_smul _ (hbW a₀).1, by rw [he₀def, Qx8.herm_smul_left', (hbW a₀).2, mul_zero]⟩
  have hbb₀ : herm (Hpk k r) (b a₀) (b a₀) = (N₀ : ℂ) := SSn.Geom.herm_self_real (b a₀)
  have he₀1 : herm (Hpk k r) e₀ e₀ = 1 := by
    rw [he₀def, Qx8.herm_smul_left', Qx8.herm_smul_right', hbb₀, Complex.star_def, Complex.conj_ofReal]
    have hq2 : ((Real.sqrt N₀ : ℝ) : ℂ) ^ 2 = (N₀ : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hN₀.le]
    have hq0 : ((Real.sqrt N₀ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    push_cast
    rw [← hq2]
    field_simp
  have hs₀ : herm (Hpk k r) (b a₀) e₀ ≠ 0 := by
    rw [he₀def, Qx8.herm_smul_right', hbb₀, Complex.star_def, Complex.conj_ofReal]
    have : (0 : ℝ) < (Real.sqrt N₀)⁻¹ * N₀ := mul_pos (inv_pos.2 hq) hN₀
    exact_mod_cast this.ne'
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  obtain ⟨F₀, hF₀⟩ := exists_frame_two n r z e₀ hz hT he₀W.1 he₀W.2 he₀1
  have hF := frame_cast (m' := n + 1 - 1) (by omega) hF₀
  set F : Fin (n + 1 - 1) → Fin (2 * r + (n + 1) + 1) → ℂ := fun t => F₀ (Fin.cast (by omega) t) with hFdef
  refine ⟨fun a t => hh (n + 1) r (uu (n + 1) r e₀ (b a)) (F t), ?_, ?_⟩
  ·
    have hsa : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun a => herm (Hpk (n + 1) r) (b a) e₀) a₀ :=
      herm_cdAt _ hbc.contDiffAt contDiffAt_const
    have hNa : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun a => (herm (Hpk (n + 1) r) (b a) (b a)).re) a₀ :=
      Complex.reCLM.contDiff.contDiffAt.comp a₀ (herm_cdAt _ hbc.contDiffAt hbc.contDiffAt)
    have hsq : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun a => Real.sqrt (herm (Hpk (n + 1) r) (b a) (b a)).re) a₀ :=
      hNa.sqrt hN₀.ne'
    have hnm : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun a => ‖herm (Hpk (n + 1) r) (b a) e₀‖) a₀ :=
      hsa.norm ℝ hs₀
    have hden : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun a => ((Real.sqrt (herm (Hpk (n + 1) r) (b a) (b a)).re * ‖herm (Hpk (n + 1) r) (b a) e₀‖ : ℝ) : ℂ)) a₀ :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp a₀ (hsq.mul hnm)
    have hden0 : ((Real.sqrt (herm (Hpk (n + 1) r) (b a₀) (b a₀)).re * ‖herm (Hpk (n + 1) r) (b a₀) e₀‖ : ℝ) : ℂ) ≠ 0 := by
      have : (0 : ℝ) < Real.sqrt N₀ * ‖herm (Hpk (n + 1) r) (b a₀) e₀‖ := mul_pos hq (norm_pos_iff.2 hs₀)
      exact_mod_cast this.ne'
    have hphi : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun a => phi (n + 1) r e₀ (b a)) a₀ :=
      by
        have h := (hconj.contDiffAt.comp a₀ hsa).mul (hden.inv hden0)
        refine h.congr_of_eventuallyEq (Eventually.of_forall fun a => ?_)
        show phi (n + 1) r e₀ (b a) = _
        unfold phi
        rw [div_eq_mul_inv]
        rfl
    have hu : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun a => uu (n + 1) r e₀ (b a)) a₀ :=
      contDiffAt_const.add (hphi.smul hbc.contDiffAt)
    obtain ⟨c, hc0, huu, -⟩ := uu_facts he₀1 hN₀ hs₀
    have huu0 : herm (Hpk (n + 1) r) (uu (n + 1) r e₀ (b a₀)) (uu (n + 1) r e₀ (b a₀)) ≠ 0 := by
      rw [huu]
      have : (0 : ℝ) < 2 + 2 * c := by linarith
      exact_mod_cast this.ne'
    refine contDiffAt_pi.2 fun t => ?_
    have hq' := ((contDiffAt_const (c := (2 : ℂ))).mul (herm_cdAt (Hpk (n + 1) r) (contDiffAt_const (c := F t)) hu)).mul
      ((herm_cdAt (Hpk (n + 1) r) hu hu).inv huu0)
    have h := (contDiffAt_const (c := F t)).add ((hq'.neg).smul hu)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun a => ?_)
    show hh (n + 1) r (uu (n + 1) r e₀ (b a)) (F t) = _
    unfold hh
    rw [div_eq_mul_inv]
    rfl
  · have hsa : ContinuousAt (fun a => herm (Hpk (n + 1) r) (b a) e₀) a₀ :=
      (herm_cdAt _ hbc.contDiffAt contDiffAt_const).continuousAt
    have hNa : ContinuousAt (fun a => (herm (Hpk (n + 1) r) (b a) (b a)).re) a₀ :=
      (Complex.reCLM.contDiff.contDiffAt.comp a₀ (herm_cdAt _ hbc.contDiffAt hbc.contDiffAt)).continuousAt
    filter_upwards [hNa.eventually (lt_mem_nhds hN₀), hsa.eventually_ne hs₀] with a hNa' hsa'
    exact frame_at hF he₀W he₀1 (hbW a) hNa' hsa'
end Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.FL
