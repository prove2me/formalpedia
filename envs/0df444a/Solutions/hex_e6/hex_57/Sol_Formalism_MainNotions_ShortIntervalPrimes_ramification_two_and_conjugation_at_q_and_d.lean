-- Prove2me | solution 1 for Formalism.MainNotions.ShortIntervalPrimes.ramification_two_and_conjugation_at_q_and_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:25:39.603133+00:00
-- url     : https://prove2.me/submissions/136a89af-2680-4436-9ef1-4865029d0cc4

import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_44.hex_be.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmoothedRemainderRealIntegralFormula
import Definitions.hex_bb.hex_91.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ExpNegLeDivPowFour
import Definitions.hex_0a.hex_c9.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_PrimesInProgressionCountLowerBound
import Definitions.hex_a4.hex_5c.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmallPrimeFactorSumBound
import Definitions.hex_ae.hex_d4.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmoothedRemainderRealHasDerivBound
import Definitions.hex_7d.hex_bf.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_PsiZeroIntegral
import Definitions.hex_d5.hex_dc.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_HasDerivAtLogSquareAntiderivative
import Definitions.hex_08.hex_b4.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ShortIntervalImpliesProgressionsStatement
import Definitions.hex_6a.hex_61.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_CharacterEstimateOfHypothesis
import Definitions.hex_83.hex_fc.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LipschitzWeightAndMinimum
import Definitions.hex_52.hex_df.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PrimeCongruenceConditions
import Definitions.hex_cc.hex_9d.Def_Formalism_ZetaNonvanishing_GzLipschitz
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_d0.hex_5f.Def_Formalism_SharpRestriction_GlobalSchurBounds_FirstClaimLemmaTwoFourOfLemmaTwoThree
import Theorems.hex_23.hex_e4.Thm_Formalism_MainNotions_ShortIntervalPrimes_Br_Fc_lip
import Theorems.hex_f4.hex_9f.Thm_Formalism_MainNotions_ShortIntervalPrimes_Br_norm_aChi_le
import Theorems.hex_b3.hex_fd.Thm_Formalism_MainNotions_ShortIntervalPrimes_Br_gChi_ne
import Theorems.hex_a4.hex_4a.Thm_Formalism_MainNotions_ShortIntervalPrimes_Br_G_eq_Gz
import Theorems.hex_a2.hex_af.Thm_Formalism_MainNotions_ShortIntervalPrimes_l21a
import Theorems.hex_da.hex_6d.Thm_Formalism_MainNotions_ShortIntervalPrimes_l21b
import Theorems.hex_03.hex_e1.Thm_Formalism_MainNotions_ShortIntervalPrimes_l21d
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_9e.hex_ee.Thm_Formalism_zetaPrimeSumErrorLipschitz


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ShortIntervalPrimes
open Finset Filter Topology ArithmeticFunction MeasureTheory Formalism.MainNotions.GlobalTheoryTheory
open Formalism.HermitianLattices.GL2PrimeSums (psum psumR Gchi Gone)
open Br
namespace Formalism.MainNotions.ShortIntervalPrimes
theorem _root_.solution : ∃ C : ℝ, 0 < C ∧ ∀ D : Formalism.BasicNotions.D7, Conclusion1 D C := by
  obtain ⟨K, hK⟩ := Formalism.zetaPrimeSumErrorLipschitz
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hK0 := abs_nonneg K
  refine ⟨|K| + (Real.log 4 + 4) + 1, by positivity, ?_⟩
  intro D N _ χ hp
  have lipG : ∀ y1 y2 : ℝ, 1 / 2 ≤ y1 → 1 / 2 ≤ y2 → |GlobalTheoryTheory.G y2 - GlobalTheoryTheory.G y1| ≤ |K| * |y2 - y1| := by
    intro y1 y2 h1 h2
    rw [G_eq_Gz, G_eq_Gz]
    exact ((hK y2 y1 h2 h1).2).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (abs_nonneg _))
  refine ⟨fun y hy => l21a χ hp y hy, fun hχ x hx => l21b χ hχ x hx, ?_, ?_, ?_, ?_,
    fun a ha w1 w2 h1 h12 => l21d χ a ha w1 w2 h1 h12⟩
  · intro hχ y hy
    have hy0 : 0 < y := by linarith
    have hly : 0 ≤ Real.log y := Real.log_nonneg hy
    have e : (fun t : ℝ => gChi χ t) = Fc (aChi χ) (logDerivativeAtOne χ) := funext (fun t => gChi_ne hχ t)
    rw [e]
    apply norm_deriv_le_of_lip' (by positivity)
    have hlt : y < y * Real.exp 1 := by
      have : 1 < Real.exp 1 := by
        have := Real.add_one_lt_exp (x := 1) one_ne_zero
        linarith
      nlinarith
    filter_upwards [Iio_mem_nhds hlt] with t ht
    have h := Fc_lip (aChi χ) (norm_aChi_le χ) (logDerivativeAtOne χ) y t hy
    rw [norm_sub_rev, Real.norm_eq_abs, abs_sub_comm t y, mul_comm]
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    have hm : Real.log (max y t) ≤ Real.log y + 1 := by
      have h1 : max y t ≤ y * Real.exp 1 := max_le hlt.le (le_of_lt ht)
      have h2 := Real.log_le_log (lt_of_lt_of_le hy0 (le_max_left y t)) h1
      rwa [Real.log_mul hy0.ne' (Real.exp_pos 1).ne', Real.log_exp] at h2
    linarith
  · intro y hy
    rw [← Real.norm_eq_abs]
    have : ‖deriv GlobalTheoryTheory.G y‖ ≤ |K| := by
      apply norm_deriv_le_of_lip' hK0
      filter_upwards [Ioi_mem_nhds (show (1 / 2 : ℝ) < y by linarith)] with t ht
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact lipG y t (by linarith) (le_of_lt ht)
    linarith
  · intro hχ y1 y2 h1 h2
    have h := Fc_lip (aChi χ) (norm_aChi_le χ) (logDerivativeAtOne χ) y2 y1 h2
    rw [gChi_ne hχ, gChi_ne hχ, mul_comm, max_comm]
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    linarith
  · intro y1 y2 h1 h2
    refine (lipG y1 y2 (by linarith) (by linarith)).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    linarith
end Formalism.MainNotions.ShortIntervalPrimes
