-- Prove2me | solution 1 for Formalism.L2.SG.Pf.diagNumC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:20:20.679198+00:00
-- url     : https://prove2.me/submissions/11ca5d07-0af3-48c7-a973-253af9926d71

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_ae.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGram
import Definitions.hex_e6.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentBlockMeasure
import Definitions.hex_4b.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictK
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_e7.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictPf
import Definitions.hex_b2.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramLocPfA
import Definitions.hex_70.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramLocPfB
import Definitions.hex_6b.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqCut
import Theorems.hex_42.hex_f4.Thm_Formalism_L2_SG_Pf_MainEqCut_sqrt_add_sq_le
import Theorems.hex_22.hex_1c.Thm_Formalism_L2_SG_Pf_MainEqCut_forty_le_exp
import Theorems.hex_85.hex_d5.Thm_Formalism_L2_SG_Pf_MainEqCut_pg_le
import Theorems.hex_50.hex_ac.Thm_Formalism_BasicNotions_Ranks_rS_two
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_d0.hex_e2.Thm_Formalism_MainNotions_BridgeLemma_eps_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_62.hex_b6.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_card
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.L2.SG.Pf.MainEqCut
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hTC : TypedCountC) : DiagNumC := by
  intro Cg cb Cw cT CT C0 A CB C4 hCB hC4
  refine ⟨0, 0, fun C' Cl _ _ D large₂ X Y u _ hK2 hT hG => ?_⟩
  have hPg := pg_le hK2 Y (hTC D X Y hT)
  have hPg0 : 0 ≤ PgC Y := Finset.prod_nonneg fun v _ => by positivity
  have hf1 : (1 : ℝ) ≤ D.R.f := by
    have hc := Formalism.MainNotions.LatticeGluingRadicals.d_card D
    have : 0 < Fintype.card (InfinitePlace D.host.E) := Fintype.card_pos
    rw [hc] at this
    exact_mod_cast this
  have hf1n : 1 ≤ D.R.f := by exact_mod_cast hf1
  have hL1 : 1 < large₂.sc.L := by
    unfold Formalism.BasicNotions.Scale.L; exact Real.one_lt_rpow large₂.sc.one_lt_alt large₂.sc.eps_pos
  have hlogb : Real.log large₂.sc.b = large₂.sc.L := by unfold Formalism.BasicNotions.Scale.b; exact Real.log_exp _
  have hm : mR D = (D.R.m : ℝ) := by unfold mR; exact_mod_cast D.R.rS_two
  have hm2 : (2 : ℝ) ≤ mR D := by rw [hm]; exact_mod_cast D.R.two_le_m
  have hm5 : (32 : ℝ) ≤ mR D ^ 5 := by
    calc (32 : ℝ) = 2 ^ 5 := by norm_num
      _ ≤ mR D ^ 5 := pow_le_pow_left₀ (by norm_num) hm2 5
  set t : ℝ := mR D ^ 5 * D.R.f * large₂.sc.L with ht
  have ht32 : 32 * (D.R.f : ℝ) ≤ t := by
    rw [ht]
    have : (32 : ℝ) * D.R.f * 1 ≤ mR D ^ 5 * D.R.f * large₂.sc.L :=
      mul_le_mul (mul_le_mul_of_nonneg_right hm5 (by positivity)) hL1.le zero_le_one (by positivity)
    linarith
  have ht0 : 0 ≤ t := by linarith
  set M : ℝ := max CB C4 with hM
  have hM0 : 0 ≤ M := le_trans hCB (le_max_left _ _)
  have hE1 : 1 ≤ Real.exp (M * t) := Real.one_le_exp (mul_nonneg hM0 ht0)
  have hgB : gamB D large₂ CB ≤ Real.exp (M * t) := by
    unfold gamB
    rw [hlogb]
    apply Real.exp_le_exp.mpr
    have : CB * mR D ^ 5 * D.R.f * large₂.sc.L = CB * t := by rw [ht]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) ht0
  have hgB0 : 0 ≤ gamB D large₂ CB := by unfold gamB; positivity
  have heL : epsL D ≤ 1 := by
    unfold epsL
    rw [Real.exp_le_one_iff]
    have hk : (1 : ℝ) ≤ D.R.k := by
      have := D.R.two_le_m; have := D.R.m_add_three_le_k
      exact_mod_cast (show 1 ≤ D.R.k by omega)
    have := Real.log_nonneg hk
    have : 0 ≤ (1 / 3 : ℝ) * D.R.k * D.R.f * Real.log D.R.k := by positivity
    linarith
  have heL0 : 0 ≤ epsL D := by unfold epsL; positivity
  have heN : epsNG D large₂ C4 ≤ Real.exp (M * t) := by
    unfold epsNG
    rw [hlogb]
    have h1 : ((2 : ℝ) ^ (D.R.k - 2 * D.R.rS - 5))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have h2 : Real.exp (C4 * mR D ^ 5 * D.R.f * large₂.sc.L) ≤ Real.exp (M * t) := by
      apply Real.exp_le_exp.mpr
      have : C4 * mR D ^ 5 * D.R.f * large₂.sc.L = C4 * t := by rw [ht]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) ht0
    calc ((2 : ℝ) ^ (D.R.k - 2 * D.R.rS - 5))⁻¹ * Real.exp (C4 * mR D ^ 5 * D.R.f * large₂.sc.L)
        ≤ 1 * Real.exp (M * t) := mul_le_mul h1 h2 (by positivity) zero_le_one
      _ = Real.exp (M * t) := one_mul _
  have heN0 : 0 ≤ epsNG D large₂ C4 := by unfold epsNG; positivity
  have hGam : (D.mem u).A.GamP = Real.exp (large₂.CGam * t) := by
    rw [← Real.exp_log (lt_trans zero_lt_one (D.mem u).A.one_lt_gammaP), large₂.Gam_eq u, ht, hm]
    congr 1; ring
  have h40 : 10 * (4 : ℝ) ^ D.R.f ≤ Real.exp t := by
    have a1 : 10 * (4 : ℝ) ^ D.R.f ≤ (40 : ℝ) ^ D.R.f := by
      have : (10 : ℝ) ≤ 10 ^ D.R.f := by
        calc (10 : ℝ) = 10 ^ 1 := by norm_num
          _ ≤ 10 ^ D.R.f := pow_le_pow_right₀ (by norm_num) hf1n
      have e : (40 : ℝ) ^ D.R.f = 10 ^ D.R.f * 4 ^ D.R.f := by rw [← mul_pow]; norm_num
      rw [e]
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have a2 : (40 : ℝ) ^ D.R.f ≤ Real.exp 32 ^ D.R.f := pow_le_pow_left₀ (by norm_num) forty_le_exp _
    have a3 : Real.exp 32 ^ D.R.f = Real.exp (D.R.f * 32) := (Real.exp_nat_mul _ _).symm
    have a4 : Real.exp (D.R.f * 32) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
    linarith
  rw [hGam]
  calc (√(PgC Y * (gamB D large₂ CB + 2 * epsL D)) + √(PgC Y * (epsL D + epsNG D large₂ C4))) ^ 2
      ≤ 2 * (PgC Y * (gamB D large₂ CB + 2 * epsL D) + PgC Y * (epsL D + epsNG D large₂ C4)) :=
        sqrt_add_sq_le (by positivity) (by positivity)
    _ = 2 * PgC Y * (gamB D large₂ CB + 3 * epsL D + epsNG D large₂ C4) := by ring
    _ ≤ 2 * (4 : ℝ) ^ D.R.f * (5 * Real.exp (M * t)) := by
        apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
        linarith
    _ = (10 * (4 : ℝ) ^ D.R.f) * Real.exp (M * t) := by ring
    _ ≤ Real.exp t * Real.exp (M * t) := mul_le_mul_of_nonneg_right h40 (by positivity)
    _ = Real.exp ((M + 1) * t) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (large₂.CGam * t) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hG ht0)
end Formalism.L2.SG.Pf
