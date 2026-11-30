-- Prove2me | solution 1 for GlobalTheory.KerStd.CofactorConverse.exists_cofactor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:25:16.088153+00:00
-- url     : https://prove2.me/submissions/8c1fba8a-4f2d-41a6-ba67-a74e55ed6a10

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_e5.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementB
import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_47.hex_d4.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_OneLetterJetKernel
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralOrbitSeries
import Theorems.hex_5f.hex_7f.Thm_GlobalTheory_KerStd_CofactorConverse_cc_rho
import Theorems.hex_ae.hex_bf.Thm_GlobalTheory_KerStd_CofactorConverse_hasSubst_rho
import Theorems.hex_9b.hex_04.Thm_GlobalTheory_KerStd_CofactorConverse_cc_xOfZ
import Theorems.hex_f3.hex_12.Thm_GlobalTheory_KerStd_CofactorConverse_map_letLog
import Theorems.hex_39.hex_a6.Thm_GlobalTheory_KerStd_CofactorConverse_entLog_eq_letLog
import Theorems.hex_36.hex_9a.Thm_GlobalTheory_KerStd_CofactorConverse_subst_xOfZ_zXY
import Theorems.hex_c9.hex_81.Thm_GlobalTheory_KerStd_CofactorConverse_sum_subst_rho_beXY
import Theorems.hex_50.hex_f8.Thm_Formalism_DworkPowerSeriesWeights_Transfer_integral_map
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_cf.hex_53.Thm_Formalism_InvariantFactorPaths_G7_LogarithmEquivalence_simeqRules
import Theorems.hex_47.hex_5f.Thm_Formalism_InvariantFactorPaths_G7_Top_mapSimeq
import Theorems.hex_ac.hex_57.Thm_Formalism_InvariantFactorPaths_G7_Top_simeqRules
import Theorems.hex_fa.hex_0f.Thm_Formalism_InvariantFactorPaths_G7_TwoVariableSwapLemmas_simeq_sum
import Theorems.hex_10.hex_9a.Thm_Formalism_InvariantFactorPaths_G7_mvExp_add
import Theorems.hex_81.hex_38.Thm_Formalism_L2_Th1_D_B4_simeq_sum
import Theorems.hex_07.hex_d2.Thm_Formalism_L2_Th1_D_BiextensionSums_simeq_sum
import Theorems.hex_a4.hex_c9.Thm_Formalism_L2_Th1_D_Pair_subst_sum
import Theorems.hex_af.hex_6b.Thm_Formalism_L2_Th1_D_TorusDerivation_subst_sum
import Theorems.hex_5c.hex_d3.Thm_Formalism_L2_Th1_D_TranslateJetMomentLawAnyIdempotentLevel_cc_zXY
import Theorems.hex_92.hex_df.Thm_Formalism_L2_Th1_D_TranslateJetMomentLawAnyIdempotentLevel_dual2
import Theorems.hex_2f.hex_7a.Thm_Formalism_L2_Th1_D_TranslateJetMomentLawAnyIdempotentLevel_subst_comb
import Theorems.hex_87.hex_55.Thm_Formalism_L2_Th1_D_TranslateJetMomentLawAnyIdempotentLevel_zXY_eq
import Theorems.hex_8c.hex_c4.Thm_Formalism_L2_Th1_D_bMinus1
import Theorems.hex_9b.hex_94.Thm_Formalism_L2_Th1_D_letterShift
import Theorems.hex_f1.hex_fa.Thm_Formalism_L2_Th1_D_meanSimeq
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_60.hex_40.Thm_P2M_Formalism_InvariantFactorPaths_G7_LogarithmEquivalence_integral_mul__d725f3beb1b3
import Theorems.hex_49.hex_1c.Thm_P2M_Formalism_InvariantFactorPaths_G7_LogarithmEquivalence_integral_subst__564f1f6f92b9
import Theorems.hex_9a.hex_48.Thm_P2M_Formalism_InvariantFactorPaths_G7_LogarithmEquivalence_subst_mvExp__fa9db9cd36a6
import Theorems.hex_12.hex_6c.Thm_P2M_Formalism_L2_Th1_D_BiextensionSums_subst_neg__523ff3cbd5a4
import Theorems.hex_41.hex_fe.Thm_P2M_Formalism_L2_Th1_D_KernelCokernelKilling_integral_X__2606e57c7606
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
noncomputable section
open scoped BigOperators
open GlobalTheory GlobalTheory.KerStd
open GlobalTheory.KerStd.CofactorConverse
open Formalism.DworkPowerSeriesWeights (Integral mvExp entLog ZV)
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq UnrOK IsLawOfLog mvExp_add)
open Formalism.L2.Th1.D
open Formalism.L2.Th1.D.Pair
open Formalism.L2.Th1.D.TranslateJetMomentLawAnyIdempotentLevel (pXY zXY_eq dual2 subst_comb)
open MvPowerSeries
variable {K0 K : Type} [NormedField K0] [IsUltrametricDist K0] [CharZero K0] [NormedField K]
  [IsUltrametricDist K] [CharZero K]
namespace GlobalTheory.KerStd.CofactorConverse
theorem _root_.solution (l d N0 N1 : ℕ) [NeZero d] (σ : K0 →+* K0) (j : K0 →+* K) (hU : UnrOK K0 l σ)
    (hj : ∀ a, ‖j a‖ = ‖a‖) (h2 : 2 ≤ d) (hd : Even d) (F : MvPowerSeries (Fin 2) K0) (hF : IsLawOfLog l F)
    (be0 : MvPowerSeries (Fin 2) K0) (hF1 : F1 F be0) (hF2 : F2 l σ be0)
    (ι : Type) [Fintype ι] [DecidableEq ι] (om oms : ι → K0) (hOw : OwOK d σ om oms)
    (hTr : TrDual d σ om oms) (ζ : K0) (hζ : IsPrimitiveRoot ζ (l ^ d - 1))
    (Φ U : MvPowerSeries (ZV d N0 N1) K) (hUi : Integral U)
    (hΦ : subst (entLog (K := K) (d := d) (N0 := N0) (N1 := N1) l) Φ =
      U * subst (entLog (K := K) (d := d) (N0 := N0) (N1 := N1) l)
        (mvExp (-∑ ab : Fin N0 × Fin N1, subst (fun s : ZMod d =>
          (X (s, ab.1, ab.2) : MvPowerSeries (ZV d N0 N1) K)) (map j (beMean (d := d) l σ be0 om oms ζ))))) :
    ∃ U0 : MvPowerSeries (Bool × ι × Fin N0 × Fin N1) K, Integral U0 ∧
      Φ = thetaInZ (d := d) l j σ om oms (mvExp (-(sumE (map j be0))) * U0) := by
  have hl : 2 ≤ l := hU.1.two_le
  obtain ⟨T, -, hT, -, hlog, -, -, -, -⟩ := bMinus1 K0 l d σ hU h2 hd ι om oms hOw hTr
  have hS := (meanSimeq K0 l d σ hU h2 hd F hF be0 hF1 hF2 ι om oms hOw hTr ζ hζ).2
  have hTs : HasSubst T := hasSubst_of_constantCoeff_zero fun s => (hT s).1
  have hx : HasSubst (xOfZ (d := d) (N0 := N0) (N1 := N1) l j σ om oms) :=
    hasSubst_of_constantCoeff_zero (cc_xOfZ hl j σ om oms)
  have hfix := hOw.2

  obtain ⟨T', hT'⟩ : ∃ T' : ZV d N0 N1 → MvPowerSeries (Bool × ι × Fin N0 × Fin N1) K,
      ∀ v, T' v = subst (rho v.2.1 v.2.2) (map j (T v.1)) := ⟨_, fun _ => rfl⟩
  have hT0 : ∀ a b s, constantCoeff (subst (rho (K := K) (ι := ι) (N0 := N0) (N1 := N1) a b) (map j (T s))) = 0 :=
    fun a b s => constantCoeff_subst_eq_zero (hasSubst_rho a b) (cc_rho a b)
      (by rw [constantCoeff_map, (hT s).1, map_zero])
  have hT'0 : ∀ v, constantCoeff (T' v) = 0 := fun v => by rw [hT']; exact hT0 _ _ _
  have hT'i : ∀ v, Integral (T' v) := fun v => by
    rw [hT']
    exact Formalism.InvariantFactorPaths.G7.LogarithmEquivalence.integral_subst' (cc_rho _ _) (fun x => KernelCokernelKilling.integral_X' _)
      (Formalism.DworkPowerSeriesWeights.Transfer.integral_map j hj (hT v.1).2)
  have hT's : HasSubst T' := hasSubst_of_constantCoeff_zero hT'0

  obtain ⟨g, hgdef⟩ : ∃ g : ZV d N0 N1 → MvPowerSeries (ZV d N0 N1) K,
      ∀ v, g v = subst (xOfZ (d := d) (N0 := N0) (N1 := N1) l j σ om oms) (T' v) := ⟨_, fun _ => rfl⟩
  have hg0 : ∀ v, constantCoeff (g v) = 0 := fun v => by
    rw [hgdef]
    exact constantCoeff_subst_eq_zero hx (cc_xOfZ hl j σ om oms) (hT'0 v)
  have hgs : HasSubst g := hasSubst_of_constantCoeff_zero hg0
  have hgE : ∀ v, subst g (entLog (K := K) l v) = X v := by
    rintro ⟨s, a, b⟩
    have hY : HasSubst (fun s' : ZMod d => (X (s', a, b) : MvPowerSeries (ZV d N0 N1) K)) :=
      hasSubst_of_constantCoeff_zero fun s' => constantCoeff_X _
    have hρ := hasSubst_rho (K := K) (ι := ι) a b
    have hmT : HasSubst fun s' => (map j (T s') : MvPowerSeries (Bool × ι) K) := hasSubst_of_constantCoeff_zero fun s' => by
      rw [constantCoeff_map, (hT s').1, map_zero]
    have hρT : HasSubst fun s' => subst (rho (K := K) (ι := ι) (N0 := N0) (N1 := N1) a b) (map j (T s')) :=
      hasSubst_of_constantCoeff_zero (hT0 a b)
    rw [entLog_eq_letLog, subst_comp_subst_apply hY hgs]
    have e : (fun s' : ZMod d => subst g (X (s', a, b) : MvPowerSeries (ZV d N0 N1) K)) =
        fun s' => subst (xOfZ (d := d) (N0 := N0) (N1 := N1) l j σ om oms)
          (subst (rho (K := K) a b) (map j (T s'))) := by
      funext s'
      rw [subst_X hgs, hgdef, hT']
    rw [e, ← subst_comp_subst_apply hρT hx, ← subst_comp_subst_apply hmT hρ, ← map_letLog l j,
      ← map_subst hTs, hlog]
    exact subst_xOfZ_zXY hl hd j σ hfix hTr s a b
  have hlg : HasSubst (entLog (K := K) (d := d) (N0 := N0) (N1 := N1) l) :=
    hasSubst_of_constantCoeff_zero fun v =>
      ((Formalism.L2.Th1.D.letterShift K l d (RingHom.id K) hU.1).2.2 N0 N1 v.2.1 v.2.2 v.1).1
  have hinv : ∀ f : MvPowerSeries (ZV d N0 N1) K, subst g (subst (entLog (K := K) l) f) = f := by
    intro f
    rw [subst_comp_subst_apply hlg hgs]
    simp only [hgE]
    rw [subst_self]
    rfl

  obtain ⟨B, hB⟩ : ∃ B : MvPowerSeries (Bool × ι × Fin N0 × Fin N1) K, B = ∑ ab : Fin N0 × Fin N1,
      subst (rho ab.1 ab.2) (map j (subst (zXY l σ om oms) (beMean (d := d) l σ be0 om oms ζ))) := ⟨_, rfl⟩
  have hSm := (Formalism.InvariantFactorPaths.G7.Top.mapSimeq K0 K _ j hj).1 _ _ hS
  have hR := Formalism.InvariantFactorPaths.G7.Top.simeqRules K (Bool × ι × Fin N0 × Fin N1)
  have hBS : Simeq B (sumE (ι := ι) (N0 := N0) (N1 := N1) (map j be0)) := by
    rw [hB, ← sum_subst_rho_beXY]
    refine BiextensionSums.simeq_sum (K := K) _ _ _ fun ab _ => ?_
    exact (Formalism.InvariantFactorPaths.G7.Top.simeqRules K (Bool × ι)).2.2.2.2 _ _ _ _ (cc_rho _ _)
      (fun x => KernelCokernelKilling.integral_X' _) hSm
  have hE0 : constantCoeff (sumE (ι := ι) (N0 := N0) (N1 := N1) (map j be0)) = 0 := by
    have h0 : constantCoeff (map j be0) = 0 := by
      rw [constantCoeff_map, ← coeff_zero_eq_constantCoeff_apply, hF1.1 0 (Or.inl rfl), map_zero]
    unfold sumE
    rw [map_sum]
    refine Finset.sum_eq_zero fun e _ => ?_
    exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero fun c => constantCoeff_X _)
      (fun c => constantCoeff_X _) h0
  have hSB := hR.2.1 _ _ hBS
  have hB0 : constantCoeff B = 0 := by
    have := hBS.1
    rwa [map_sub, hE0, sub_zero] at this
  have hnE : constantCoeff (-(sumE (ι := ι) (N0 := N0) (N1 := N1) (map j be0))) = 0 := by
    rw [map_neg, hE0, neg_zero]
  have hnB : constantCoeff (-B) = 0 := by rw [map_neg, hB0, neg_zero]
  have hxB : subst (xOfZ (d := d) (N0 := N0) (N1 := N1) l j σ om oms) B =
      ∑ ab : Fin N0 × Fin N1, subst (fun s : ZMod d =>
        (X (s, ab.1, ab.2) : MvPowerSeries (ZV d N0 N1) K)) (map j (beMean (d := d) l σ be0 om oms ζ)) := by
    rw [hB, subst_sum hx]
    refine Finset.sum_congr rfl fun ab _ => ?_
    have hz : HasSubst (zXY (d := d) l σ om oms) :=
      hasSubst_of_constantCoeff_zero (TranslateJetMomentLawAnyIdempotentLevel.cc_zXY hl σ om oms)
    have hmz : HasSubst fun s : ZMod d => map j (zXY (d := d) l σ om oms s) :=
      hasSubst_of_constantCoeff_zero fun s => by
        rw [constantCoeff_map, TranslateJetMomentLawAnyIdempotentLevel.cc_zXY hl σ om oms, map_zero]
    have hρ := hasSubst_rho (K := K) (ι := ι) ab.1 ab.2
    have hρz : HasSubst fun s : ZMod d => subst (rho (K := K) ab.1 ab.2) (map j (zXY (d := d) l σ om oms s)) :=
      hasSubst_of_constantCoeff_zero fun s => constantCoeff_subst_eq_zero hρ (cc_rho _ _)
        (by rw [constantCoeff_map, TranslateJetMomentLawAnyIdempotentLevel.cc_zXY hl σ om oms, map_zero])
    rw [map_subst hz, subst_comp_subst_apply hmz hρ, subst_comp_subst_apply hρz hx]
    congr 1
    funext s
    exact subst_xOfZ_zXY hl hd j σ hfix hTr s ab.1 ab.2
  refine ⟨subst T' U * mvExp (sumE (map j be0) - B),
    Formalism.InvariantFactorPaths.G7.LogarithmEquivalence.integral_mul' (Formalism.InvariantFactorPaths.G7.LogarithmEquivalence.integral_subst' hT'0 hT'i hUi) hSB.2, ?_⟩
  have hmain : mvExp (-(sumE (ι := ι) (N0 := N0) (N1 := N1) (map j be0))) *
      (subst T' U * mvExp (sumE (map j be0) - B)) = subst T' U * mvExp (-B) := by
    rw [mul_left_comm, ← mvExp_add hnE hSB.1]
    congr 2
    ring
  have hgx : subst (xOfZ (d := d) (N0 := N0) (N1 := N1) l j σ om oms) (subst T' U) = subst g U := by
    rw [subst_comp_subst_apply hT's hx]
    congr 1
    funext v
    exact (hgdef v).symm
  have hΦ2 := congrArg (subst g) hΦ
  rw [hinv, subst_mul hgs, hinv] at hΦ2
  rw [hΦ2]
  unfold thetaInZ
  rw [hmain, subst_mul hx, hgx, Formalism.InvariantFactorPaths.G7.LogarithmEquivalence.subst_mvExp' hx hnB, BiextensionSums.subst_neg' hx, hxB]
end GlobalTheory.KerStd.CofactorConverse
