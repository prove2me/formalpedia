-- Prove2me | solution 1 for Formalism.MainNotions.InterlacingSignCuts.levelSizes_of_ThS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:52:55.686798+00:00
-- url     : https://prove2.me/submissions/a43590c3-4d23-4f58-8ab4-7a0371d8f79c

import Definitions.hex_46.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialChainStatements
import Definitions.hex_26.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEstimateTheorem
import Definitions.hex_e1.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_HereditaryPositivity
import Definitions.hex_93.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialLemmaE
import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Definitions.hex_6e.hex_32.Def_Formalism_FormalDegreeBessel_FinalWR
import Definitions.hex_18.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BoxOne
import Definitions.hex_5b.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualVolumePowerIdentity
import Definitions.hex_a7.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChebyshevExtremalPolynomials
import Definitions.hex_f3.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FacSuccOfNotMem
import Definitions.hex_cf.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdditiveCharacterPsi
import Definitions.hex_6e.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AffineChangeOfVariables
import Definitions.hex_4a.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerBlockPoint
import Definitions.hex_d3.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousInvUpper
import Definitions.hex_a5.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralConvergesAbs
import Definitions.hex_dc.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Markov
import Definitions.hex_50.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneLevelInequality
import Definitions.hex_4d.hex_e4.Def_Formalism_LatticeTheta_ThetaShiftInversion
import Mathlib
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_79.hex_ca.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalDataRealPlace
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_c7.hex_4e.Def_Formalism_LatticeRigidity_RecursionUnrestrictedFalse
import Definitions.hex_bd.hex_7a.Def_Formalism_HermitianCurvature_StatementTA
import Definitions.hex_f5.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OscillatoryIntegralBounds
import Theorems.hex_03.hex_38.Thm_Formalism_MainNotions_InterlacingSignCuts_f_pos
import Theorems.hex_d0.hex_40.Thm_Formalism_MainNotions_InterlacingSignCuts_minFac_nonneg
import Theorems.hex_d0.hex_7b.Thm_Formalism_MainNotions_InterlacingSignCuts_nrmHalf_pos
import Theorems.hex_e4.hex_d9.Thm_Formalism_MainNotions_InterlacingSignCuts_latSum_of_core
import Theorems.hex_45.hex_4b.Thm_Formalism_MainNotions_InterlacingSignCuts_x_le_ThInvF
import Theorems.hex_0b.hex_d2.Thm_Formalism_MainNotions_InterlacingSignCuts_Lam_le_ThInvF
import Theorems.hex_3b.hex_7e.Thm_Formalism_MainNotions_InterlacingSignCuts_prod_div_norm_le_sup
import Theorems.hex_e7.hex_2d.Thm_Formalism_MainNotions_InterlacingSignCuts_ThS_pow
import Theorems.hex_bd.hex_1e.Thm_Formalism_MainNotions_InterlacingSignCuts_ThS_pow_le
import Theorems.hex_7b.hex_4b.Thm_Formalism_MainNotions_InterlacingSignCuts_num_block
import Theorems.hex_5b.hex_71.Thm_Formalism_MainNotions_InterlacingSignCuts_num_first
import Theorems.hex_93.hex_44.Thm_Formalism_MainNotions_InterlacingSignCuts_ThInvF_pos
import Theorems.hex_66.hex_f0.Thm_Formalism_MainNotions_InterlacingSignCuts_volB_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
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
open NumberField Finset
open scoped nonZeroDivisors
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.InterlacingSignCuts
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.FourierDecayAlt.TA
attribute [local instance] Classical.propDecidable
namespace Formalism.MainNotions.InterlacingSignCuts
theorem _root_.solution (K : ℕ) (hK : 4 ≤ K) (C4 : ℝ) (hC4 : 1 ≤ C4) : ∃ C0 : ℝ, 1 ≤ C0 ∧
    ∀ (D : D7) (C1 C2 N T T' : ℝ) (δ : D.host.E) (x : D.what₂.Tau → LocalDataRealPlace D) (L : LatticeDataWithDual D) (Kd : KernelData D)
      (Lv : ℕ → AddSubgroup D.host.E), ArithAx D L Kd → SzOK D C1 C2 N T T' δ x L Lv →
      C0 ≤ ThS D C1 C2 N T T' δ x L → 4 < ThS D C1 C2 N T T' δ x L →
      ∃ ep1 ep3 : ℝ, ∀ i ∈ Icc 1 (D.R.rS + 1),
        LevelSizes (taData D L Kd Lv) (D.what₂.Tau → Option Bool) (prof1 D C1 C2 N T T' δ x K i)
          (prof3 D C1 C2 N T T' δ x K i) ep1 (fun _ => ep3) (bdB D C1 C2 N T T' δ x L C4 i)
          ((C0 * ThS D C1 C2 N T T' δ x L ^ (-((K : ℝ) - 5 / 2))) ^ D.R.f)
          ((C0 / ThS D C1 C2 N T T' δ x L) ^ D.R.f) i := by
  obtain ⟨C, hC0, hC⟩ := latSum_of_core
  have hKr : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  set E : ℝ := (K : ℝ) - 5 / 2 with hE
  have hE1 : 1 ≤ E := by rw [hE]; linarith
  set B2 : ℝ := (2 : ℝ) ^ E with hB2
  have hB21 : 1 ≤ B2 := Real.one_le_rpow (by norm_num) (by linarith)
  refine ⟨4 * C4 + 3 * C * B2 + 1, by nlinarith [mul_nonneg hC0 (by linarith : (0 : ℝ) ≤ B2)], ?_⟩
  intro D C1 C2 N T T' δ x L Kd Lv hAx hOK hΘC hΘ4
  set C0 : ℝ := 4 * C4 + 3 * C * B2 + 1 with hC0def
  set Θ : ℝ := ThS D C1 C2 N T T' δ x L with hΘ
  have hCB : 0 ≤ C * B2 := mul_nonneg hC0 (by linarith)
  have hC01 : 1 ≤ C0 := by rw [hC0def]; nlinarith
  have hΘ0 : 0 < Θ := by linarith
  set A : ℝ := Θ ^ (-E) with hA
  have hA0 : 0 ≤ A := Real.rpow_nonneg hΘ0.le _
  have hhalf : (Θ / 2) ^ (-E) = A * B2 := by
    rw [Real.div_rpow hΘ0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
  have hf := f_pos D
  have hY := ThInvF_pos hOK
  set Y : ℝ := ThInvF D C1 C2 N T T' δ x L with hYdef
  have hΘf : Θ ^ D.R.f = Y⁻¹ := ThS_pow D C1 C2 N T T' δ x L hY

  have hA1 : C0 * A ≤ 1 := by
    have h1 : A ≤ Θ ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_neg_one] at h1
    calc C0 * A ≤ C0 * Θ⁻¹ := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ ≤ Θ * Θ⁻¹ := mul_le_mul_of_nonneg_right hΘC (inv_nonneg.2 hΘ0.le)
      _ = 1 := mul_inv_cancel₀ hΘ0.ne'
  set ep : ℝ := (C0 * A) ^ D.R.f with hep
  have hep0 : 0 ≤ ep := by positivity
  have hep1 : ep ≤ 1 := pow_le_one₀ (by positivity) hA1
  set ep1 : ℝ := (C * A) ^ D.R.f with hep1def
  set ep3 : ℝ := (C * (Θ / 2) ^ (-E)) ^ D.R.f with hep3def
  have hcard : (Fintype.card (D.what₂.Tau → Option Bool) : ℝ) = 3 ^ D.R.f := by
    simp [D.what₂.card_Tau]
  have hep3_0 : 0 ≤ ep3 := by rw [hep3def, hhalf]; positivity
  have h3ep : (Fintype.card (D.what₂.Tau → Option Bool) : ℝ) * ep3 ≤ ep := by
    rw [hcard, hep3def, hhalf, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have : 3 * (C * (A * B2)) = (3 * C * B2) * A := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by rw [hC0def]; linarith) hA0
  have h3ep0 : 0 ≤ (Fintype.card (D.what₂.Tau → Option Bool) : ℝ) * ep3 := by positivity
  have hep1le : ep1 ≤ ep := by
    refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ?_ hA0) _
    rw [hC0def]; nlinarith
  have hep1_0 : 0 ≤ ep1 := by positivity
  have ha : (C0 / Θ) ^ D.R.f = C0 ^ D.R.f * Y := by
    rw [div_pow, hΘf, div_inv_eq_mul]
  refine ⟨ep1, ep3, fun i hi => ?_⟩
  obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hi
  refine ⟨⟨fun l => ?_, fun S hS => ?_⟩, fun s hs hnt => ⟨fun l => ?_, fun S hS => ?_⟩, hep3_0, ?_, fun s hs => ?_⟩
  · exact Finset.prod_nonneg fun v _ => minFac_nonneg _ _ (hOK.x_pos i v).le (norm_nonneg _) K
  ·
    have haa := hOK.aaV_ne i 1 ⟨hi1, le_rfl, by omega⟩
    exact hC D _ haa _ Θ K (hOK.x_pos i) (by linarith) (by omega)
      (ThS_pow_le D C1 C2 N T T' δ x L (Finset.prod_pos fun v _ => hOK.x_pos i v) (nrmHalf_pos D _ haa)
        (x_le_ThInvF D C1 C2 N T T' δ x L i hi1 hi2)) S
      (fun l hl => ⟨hOK.dual_mem i hi1 hi2 l (hS l hl).1, (hS l hl).2⟩)
  · refine Finset.prod_nonneg fun v _ => minFac_nonneg _ _ ?_ (norm_nonneg _) K
    unfold thr3; split_ifs
    · exact (hOK.l_pos _ _ v).le
    · exact (mul_pos two_pos (hOK.p_pos _ v)).le
  ·
    obtain ⟨hs1, hs2⟩ := Finset.mem_Icc.1 hs
    have hnt' : ¬ (i = D.R.rS + 1 ∧ s = 1) := hnt
    have hblk : IsBlockSL2Embedding D (i - s + 1) s := ⟨by omega, hs1, by omega⟩
    have haP := hOK.aaP_ne _ _ hblk
    have hnP := nrmHalf_pos D _ haP
    have hmem : ∀ l ∈ S, l ∈ L.aaP (i - s + 1) s ∧ l ≠ 0 := fun l hl => by
      refine ⟨hOK.lift_mem _ _ hblk l ?_, (hS l hl).2⟩
      have h1 : l ∈ (if i = D.R.rS + 1 ∧ s = 1 then (⊤ : AddSubgroup D.host.E)
          else (L.La' (i - s + 1) s).toAddSubgroup) := (hS l hl).1
      rw [if_neg hnt', Submodule.mem_toAddSubgroup] at h1
      exact h1
    have hpos : ∀ v, 0 < thr3 D C1 C2 N T T' δ x i s v := fun v => by
      unfold thr3; split_ifs
      · exact hOK.l_pos _ _ v
      · exact mul_pos two_pos (hOK.p_pos _ v)
    refine hC D _ haP _ (Θ / 2) K hpos (by linarith) (by omega) ?_ S hmem
    by_cases hir : i ≤ D.R.rS
    · have hnV := nrmHalf_pos D _ (hOK.aaV_ne (i - s + 1) (s + 1) ⟨by omega, by omega, by omega⟩)
      have hP : 0 < ∏ v, LamSz D C1 C2 N (kaV D δ v) T T' (x v) (i - s + 1) (s + 1) :=
        Finset.prod_pos fun v _ => hOK.l_pos _ _ v
      have e1 : (∏ v, thr3 D C1 C2 N T T' δ x i s v) =
          ∏ v, LamSz D C1 C2 N (kaV D δ v) T T' (x v) (i - s + 1) (s + 1) :=
        Finset.prod_congr rfl fun v _ => by simp [thr3, hir, szL]
      rw [e1]
      have h2 := Lam_le_ThInvF D C1 C2 N T T' δ x L (i - s + 1) (s + 1) (by omega) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at h2
      have h3 := ThS_pow_le D C1 C2 N T T' δ x L hP hnP
        (le_trans (div_le_div_of_nonneg_left hP.le (lt_min hnV hnP) (min_le_right _ _)) h2)
      refine le_trans (pow_le_pow_left₀ (by linarith) (by linarith) _) h3
    · have hi3 : i = D.R.rS + 1 := by omega
      have hs3 : 2 ≤ s := by
        by_contra hc
        exact hnt' ⟨hi3, by omega⟩
      have hP : 0 < ∏ v, LamPSz D C1 C2 N (kaV D δ v) T T' (x v) (i - s + 1) :=
        Finset.prod_pos fun v _ => hOK.p_pos _ v
      have e1 : (∏ v, thr3 D C1 C2 N T T' δ x i s v) =
          2 ^ D.R.f * ∏ v, LamPSz D C1 C2 N (kaV D δ v) T T' (x v) (i - s + 1) := by
        rw [← D.what₂.card_Tau, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun v _ => by simp [thr3, hir, szP]
      rw [e1]
      have h2 := prod_div_norm_le_sup D C1 C2 N T T' δ x L (i - s + 1) (by omega) (by omega)
      have e2 : D.R.rS + 2 - (i - s + 1) = s := by omega
      rw [e2] at h2
      have h3 := ThS_pow_le D C1 C2 N T T' δ x L hP hnP h2
      rw [div_pow, div_mul_eq_div_div_swap]
      exact div_le_div_of_nonneg_right h3 (by positivity)
  · exact num_first h3ep0 h3ep hep1_0 hep1le
  ·
    obtain ⟨hs1, hs2⟩ := Finset.mem_Icc.1 hs
    have he := hAx.2.2.1 i hi1 hi2
    have hvol : ∀ s' ∈ Ico 1 s, 0 ≤ Real.pi ^ D.R.f * volB D C1 C2 N T T' δ x L (i - s + 1) s' ∧
        Real.pi ^ D.R.f * volB D C1 C2 N T T' δ x L (i - s + 1) s' ≤ Real.pi ^ D.R.f * Y ^ 2 := fun s' hs' => by
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hs'
      have h3 := volB_le hOK (i - s + 1) s' (by omega) h1 (by omega)
      have hpi : 0 ≤ Real.pi ^ D.R.f := by positivity
      exact ⟨mul_nonneg hpi h3.1, mul_le_mul_of_nonneg_left h3.2 hpi⟩
    have hprod0 : 0 ≤ ∏ s' ∈ Ico 1 s, (Real.pi ^ D.R.f * volB D C1 C2 N T T' δ x L (i - s + 1) s') :=
      Finset.prod_nonneg fun s' hs' => (hvol s' hs').1
    have hprod : ∏ s' ∈ Ico 1 s, (Real.pi ^ D.R.f * volB D C1 C2 N T T' δ x L (i - s + 1) s') ≤
        (Real.pi ^ D.R.f * Y ^ 2) ^ (s - 1) := by
      have := Finset.prod_le_prod (fun s' hs' => (hvol s' hs').1) (fun s' hs' => (hvol s' hs').2)
      simpa using this
    have hC4p : 0 ≤ C4 ^ (D.R.f * s) := by positivity
    have hB0 : 0 ≤ bdB D C1 C2 N T T' δ x L C4 i s := mul_nonneg hC4p hprod0
    refine ⟨hB0, ?_⟩
    rw [ha]
    refine num_block hC4 (by rw [hC0def]; linarith) hY.le hf hs1 (by linarith) (by linarith) ?_ ?_ hB0
      (mul_le_mul_of_nonneg_left hprod hC4p)
    · show 0 ≤ 1 + Kd.e i
      linarith [he.1]
    · show 1 + Kd.e i ≤ 2
      linarith [he.2]
end Formalism.MainNotions.InterlacingSignCuts
