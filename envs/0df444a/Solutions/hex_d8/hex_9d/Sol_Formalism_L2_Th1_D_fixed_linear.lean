-- Prove2me | solution 1 for Formalism.L2.Th1.D.fixed_linear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T09:10:40.110675+00:00
-- url     : https://prove2.me/submissions/b56025f8-cff9-491b-9edd-aa97daf39268

import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_76.hex_8c.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_CoboundaryCommutesHomomorphism
import Definitions.hex_02.hex_8d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementC
import Definitions.hex_4a.hex_3c.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_FirstLevelFromUniversal
import Definitions.hex_10.hex_69.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_PhNormFromDatum
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_ConstantCoeffVecConsPairEqZero
import Definitions.hex_5f.hex_df.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_Closure
import Definitions.hex_25.hex_56.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLevelOfNormHolds
import Theorems.hex_d5.hex_7a.Thm_Formalism_L2_Th1_D_BrC_logPair
import Theorems.hex_34.hex_ac.Thm_Formalism_L2_Th1_D_BrC_coeffCont_subst2
import Theorems.hex_89.hex_d3.Thm_Formalism_L2_Th1_D_BrC_of_closed_nat
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_62.hex_a9.Thm_Formalism_FG_InjVAux_HasOrd_sub
import Theorems.hex_68.hex_51.Thm_Formalism_G_LogP_hX0
import Theorems.hex_ec.hex_13.Thm_Formalism_G_LogP_hX1
import Theorems.hex_82.hex_7f.Thm_Formalism_G_LogP_hs2
import Theorems.hex_13.hex_72.Thm_Formalism_InvariantFactorPaths_G7_GramFrameCompositionLinFacts_hs2
import Theorems.hex_03.hex_82.Thm_Formalism_InvariantFactorPaths_G7_GramFrameCompositionLinFacts_subst_swap2
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_46.hex_8b.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_C_mul
import Theorems.hex_2c.hex_7d.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_const
import Theorems.hex_55.hex_8f.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_sub
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_59.hex_df.Thm_Formalism_L2_Th1_C_Clo_coeffCont_fmul
import Theorems.hex_27.hex_4c.Thm_Formalism_L2_Th1_C_Clo_endInt_natCast
import Theorems.hex_62.hex_f7.Thm_Formalism_L2_Th1_C_Clo_isClosed_LG
import Theorems.hex_62.hex_40.Thm_Formalism_L2_Th1_C_Dict_constantCoeff_vecCons_pair_eq_zero
import Theorems.hex_e8.hex_b9.Thm_Formalism_L2_Th1_C_Dict_constantCoeff_vec_three_eq_zero
import Theorems.hex_d2.hex_53.Thm_Formalism_L2_Th1_C_Dict_law_eq
import Theorems.hex_29.hex_93.Thm_Formalism_L2_Th1_C_JetSubstitutionLemmas_fmul_one
import Theorems.hex_4a.hex_25.Thm_Formalism_L2_Th1_C_Pts_constantCoeff_fadd
import Theorems.hex_bc.hex_d0.Thm_Formalism_L2_Th1_C_Pts_constantCoeff_fmul
import Theorems.hex_bd.hex_97.Thm_Formalism_L2_Th1_C_Pts_fadd_eq_substMv
import Theorems.hex_87.hex_28.Thm_Formalism_L2_Th1_C_Pts_fadd_zero
import Theorems.hex_06.hex_39.Thm_Formalism_L2_Th1_C_Pts_fmul_add
import Theorems.hex_30.hex_25.Thm_Formalism_L2_Th1_C_Pts_fmul_eq_subst_mulBy
import Theorems.hex_1a.hex_3f.Thm_Formalism_L2_Th1_C_Pts_fmul_one
import Theorems.hex_42.hex_c0.Thm_Formalism_L2_Th1_C_Pts_fmul_zero_left
import Theorems.hex_6c.hex_72.Thm_Formalism_L2_Th1_C_Pts_intMv_X
import Theorems.hex_da.hex_b3.Thm_Formalism_L2_Th1_C_Pts_isPt_fmul
import Theorems.hex_6b.hex_79.Thm_Formalism_L2_Th1_C_unit_ball_closed
import Theorems.hex_cd.hex_a0.Thm_Formalism_L2_Th1_D_InverseCommuting_sim_add
import Theorems.hex_16.hex_2b.Thm_Formalism_L2_Th1_D_InverseCommuting_sim_refl
import Theorems.hex_d7.hex_fc.Thm_Formalism_L2_Th1_D_InverseCommuting_sim_symm
import Theorems.hex_e0.hex_b4.Thm_Formalism_L2_Th1_D_InverseCommuting_sim_trans
import Theorems.hex_88.hex_50.Thm_Formalism_L2_Th1_D_Pair_hs2
import Theorems.hex_6b.hex_0a.Thm_Formalism_L2_Th1_D_Pair_simeq_of_sub
import Theorems.hex_fc.hex_eb.Thm_Formalism_L2_Th1_D_Pair_subst_first_coboundary_three
import Theorems.hex_69.hex_f8.Thm_Formalism_L2_Th1_D_Pair_subst_swap2
import Theorems.hex_b1.hex_73.Thm_Formalism_L2_Th1_D_TraceNormBounds_sim_subst0
import Theorems.hex_e9.hex_ce.Thm_Formalism_LT_InvIntP_Low_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq DivAB d1 swap2 in3 cob UnrOK IsLawOfLog)
open BrC
namespace Formalism.L2.Th1.D
theorem _root_.solution : FixedLinear := by
  intro K _ _ _ l σ hU F hF be0 hF1 n hn hs
  have hl : 2 ≤ l := hU.1.two_le
  have hP := logPair (K := K) hl
  have hFe := C.Dict.law_eq hP hF.1 hF.2.2
  have hFG : C.FGInt (Formalism.G.unitBall K) (lgF K l) (expF K l) := by
    rw [C.FGInt, ← hFe]
    exact hF.2.1
  have hX0 : MvPowerSeries.constantCoeff (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) K) = 0 :=
    MvPowerSeries.constantCoeff_X 0
  have hX1 : MvPowerSeries.constantCoeff (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) K) = 0 :=
    MvPowerSeries.constantCoeff_X 1
  have permutedRowProductSplitSum : C.IsPt (Formalism.G.unitBall K) (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) K) :=
    ⟨hX1, C.Pts.intMv_X 1⟩
  have hbe : MvPowerSeries.constantCoeff be0 = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact hF1.1 0 (Or.inl rfl)

  have hadd : ∀ y y' : MvPowerSeries (Fin 2) K, C.IsPt (Formalism.G.unitBall K) y →
      C.IsPt (Formalism.G.unitBall K) y' →
      Simeq (MvPowerSeries.subst ![MvPowerSeries.X 0, C.fadd (lgF K l) (expF K l) y y'] be0)
        (MvPowerSeries.subst ![MvPowerSeries.X 0, y] be0 +
          MvPowerSeries.subst ![MvPowerSeries.X 0, y'] be0) := by
    intro y y' hy hy'
    have h := TraceNormBounds.sim_subst0 (φ := ![y, y', MvPowerSeries.X 0]) (C.Dict.constantCoeff_vec_three_eq_zero hy.1 hy'.1 hX0)
      (by
        intro i
        fin_cases i
        · exact hy.2
        · exact hy'.2
        · exact C.Pts.intMv_X (R := Formalism.G.unitBall K) 0) hF1.2.2
    have hc : MvPowerSeries.constantCoeff (MvPowerSeries.subst ![y, y'] F) = 0 := by
      rw [hFe, ← C.Pts.fadd_eq_substMv hP hy.1 hy'.1]
      exact C.Pts.constantCoeff_fadd hP hy.1 hy'.1
    rw [Pair.subst_first_coboundary_three hF.1 hy.1 hy'.1 hX0, Pair.subst_swap2 hc hX0, Pair.subst_swap2 hy.1 hX0,
      Pair.subst_swap2 hy'.1 hX0] at h
    rw [C.Pts.fadd_eq_substMv hP hy.1 hy'.1, ← hFe]
    exact Pair.simeq_of_sub h
  have hid : MvPowerSeries.subst ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) K), MvPowerSeries.X 1]
      be0 = be0 := by
    have ev : ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) K), MvPowerSeries.X 1] =
        MvPowerSeries.X := by
      funext i
      fin_cases i <;> rfl
    rw [ev, MvPowerSeries.subst_self]
    rfl

  have hnat : ∀ m : ℕ, Simeq (MvPowerSeries.subst ![MvPowerSeries.X 0,
      C.fmul (lgF K l) (expF K l) (m : K) (MvPowerSeries.X 1)] be0)
      (MvPowerSeries.C (m : K) * be0) := by
    intro m
    induction m with
    | zero =>
      have p0 : C.IsPt (Formalism.G.unitBall K) (0 : MvPowerSeries (Fin 2) K) :=
        ⟨map_zero _, fun _ => by rw [map_zero]; exact Subring.zero_mem _⟩
      have h := hadd 0 0 p0 p0
      rw [C.Pts.fadd_zero hP (map_zero _)] at h
      rw [Nat.cast_zero, C.Pts.fmul_zero_left hP, map_zero, zero_mul]
      refine InverseCommuting.sim_symm ?_
      unfold Simeq at h ⊢
      rwa [sub_add_cancel_left, ← zero_sub] at h
    | succ m ih =>
      have pm : C.IsPt (Formalism.G.unitBall K)
          (C.fmul (lgF K l) (expF K l) (m : K) (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) K)) :=
        C.Pts.isPt_fmul hP (C.Clo.endInt_natCast hP hFG m) permutedRowProductSplitSum
      have h := hadd _ _ pm permutedRowProductSplitSum
      rw [hid] at h
      rw [Nat.cast_succ, C.Pts.fmul_add hP _ _ hX1, C.Pts.fmul_one hP hX1, map_add, map_one, add_mul,
        one_mul]
      exact InverseCommuting.sim_trans h (InverseCommuting.sim_add ih (InverseCommuting.sim_refl _))

  have hcc : ∀ z : K, MvPowerSeries.constantCoeff
      (C.fmul (lgF K l) (expF K l) z (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) K)) = 0 :=
    fun z => C.Pts.constantCoeff_fmul hP z hX1
  have hclosed : IsClosed {z : K | Simeq (MvPowerSeries.subst ![MvPowerSeries.X 0,
      C.fmul (lgF K l) (expF K l) z (MvPowerSeries.X 1)] be0) (MvPowerSeries.C z * be0)} := by
    refine C.Clo.isClosed_LG (C.unit_ball_closed K)
      (f := fun z : K => MvPowerSeries.subst ![MvPowerSeries.X 0,
        C.fmul (lgF K l) (expF K l) z (MvPowerSeries.X 1)] be0 - MvPowerSeries.C z * be0)
      ((coeffCont_subst2 (C.Clo.CoeffCont.const _)
        (C.Clo.coeffCont_fmul hP.1 _ continuous_id hX1) (fun _ => hX0) hcc be0).sub
        (C.Clo.CoeffCont.C_mul continuous_id (C.Clo.CoeffCont.const _))) ?_
    intro z
    rw [map_sub, map_mul, hbe, mul_zero, sub_zero]
    exact MvPowerSeries.constantCoeff_subst_eq_zero (Pair.hs2 hX0 (hcc z))
      (C.Dict.constantCoeff_vecCons_pair_eq_zero hX0 (hcc z)) hbe
  have hfin := of_closed_nat hU hclosed hnat hn hs
  rw [C.Pts.fmul_eq_subst_mulBy hP n hX1] at hfin
  exact hfin
end Formalism.L2.Th1.D
