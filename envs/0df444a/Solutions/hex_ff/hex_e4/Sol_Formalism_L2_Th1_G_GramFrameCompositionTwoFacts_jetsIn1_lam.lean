-- Prove2me | solution 1 for Formalism.L2.Th1.G.GramFrameCompositionTwoFacts.jetsIn1_lam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:44:03.065056+00:00
-- url     : https://prove2.me/submissions/399afe11-c233-4f6f-9f8a-14f856577feb

import Definitions.hex_26.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_StatementT
import Definitions.hex_a0.hex_21.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Hurwitz
import Definitions.hex_f9.hex_23.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_HurwitzB
import Definitions.hex_f7.hex_b3.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveSecondLogDerivative
import Definitions.hex_13.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_BridgeTwoMore
import Definitions.hex_93.hex_0a.Def_Formalism_GaussJetBounds_FinalB
import Definitions.hex_cc.hex_8e.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_ThetaZeroJetsCurveHolds
import Theorems.hex_a3.hex_80.Thm_Formalism_L2_Th1_G_GramFrameCompositionTwoFacts_fact_coeff_lam
import Theorems.hex_5f.hex_77.Thm_Formalism_L2_Th1_G_GramFrameCompositionTwoFacts_coeff_zero_lam
import Theorems.hex_dd.hex_96.Thm_Formalism_L2_Th1_G_GramFrameCompositionTwoFacts_coeff_one_lam
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_f2.hex_58.Thm_Formalism_L2_Th1_A_coeffMem
import Theorems.hex_16.hex_0b.Thm_Formalism_L2_Th1_A_expSpec
import Theorems.hex_0e.hex_3d.Thm_Formalism_L2_Th1_A_jetMem
import Theorems.hex_75.hex_19.Thm_Formalism_L2_Th1_A_plusFlow
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_e0.hex_4e.Thm_Formalism_L2_Th1_C_JetSubstitutionLemmas_cc_subst1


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
open Finset
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.G
open Formalism.L2.Th1.C
open Formalism.L2.Th1.A (logSer expSer wpReg xPlus)
open Formalism.G (unitBall)
open Formalism.DworkPowerSeriesWeights (JetsIntegral jetPair)
open Formalism.L2.Th1.G.GramFrameCompositionTwoFacts
variable {K : Type} [Field K] [CharZero K]
namespace Formalism.L2.Th1.G.GramFrameCompositionTwoFacts
theorem _root_.solution {R : Subring K} (W : WeierstrassCurve K) (hW : CoeffIn R W) (x0 y0 s2 : K)
    (hE : W.toAffine.Equation x0 y0) (hx : x0 ∈ R) (hy : y0 ∈ R) (hs : x0 + W.b₂ / 12 + s2 ∈ R) :
    JetsIn1 R (lam (wTr W x0 y0) s2) := by
  obtain ⟨w1, w2, w3, w4, w6⟩ := hW
  have hint : ∀ n, PowerSeries.coeff n (xPlus W x0 y0) ∈ R := fun n =>
    ((Formalism.L2.Th1.A.coeffMem K W R w1 w2 w3 w4 w6).2.2.2.2.2.2.2.2.2.2 x0 hx y0 hy n).1
  have hj := (Formalism.L2.Th1.A.jetMem K W R w1 w2 w3 w4 w6).2.1 (xPlus W x0 y0) hint
  intro n
  match n with
  | 0 => rw [coeff_zero_lam, mul_zero]; exact R.zero_mem
  | 1 => rw [coeff_one_lam, mul_zero]; exact R.zero_mem
  | 2 =>
    have h := fact_coeff_lam (wTr W x0 y0) s2 0
    rw [zero_add] at h
    rw [h, if_pos rfl, Nat.factorial_zero, Nat.cast_one, one_mul, wTr, map_add,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      JetSubstitutionLemmas.cc_subst1 (Formalism.L2.Th1.A.expSpec K W).1, (Formalism.L2.Th1.A.plusFlow K W x0 y0 hE).2.1,
      PowerSeries.constantCoeff_C]
    exact hs
  | k + 3 =>
    have h := fact_coeff_lam (wTr W x0 y0) s2 (k + 1)
    rw [h, if_neg (Nat.succ_ne_zero k), add_zero, wTr, map_add, PowerSeries.coeff_C,
      if_neg (Nat.succ_ne_zero k), add_zero]
    exact hj (k + 1)
end Formalism.L2.Th1.G.GramFrameCompositionTwoFacts
