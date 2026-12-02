-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.MergeGL2.boxTail_CVal0_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T12:45:57.239289+00:00
-- url     : https://prove2.me/submissions/f640bfb9-4272-414e-92b6-b3a21b5ed5fc

import Definitions.hex_52.hex_df.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PrimeCongruenceConditions
import Definitions.hex_4f.hex_33.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_AnalyticFirstToLatticeDiscriminant
import Definitions.hex_44.hex_be.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmoothedRemainderRealIntegralFormula
import Mathlib
import Definitions.hex_bb.hex_91.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ExpNegLeDivPowFour
import Definitions.hex_0a.hex_c9.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_PrimesInProgressionCountLowerBound
import Definitions.hex_a4.hex_5c.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmallPrimeFactorSumBound
import Definitions.hex_7d.hex_bf.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_PsiZeroIntegral
import Definitions.hex_d5.hex_dc.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_HasDerivAtLogSquareAntiderivative
import Definitions.hex_08.hex_b4.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ShortIntervalImpliesProgressionsStatement
import Definitions.hex_5b.hex_50.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SizeEstimates
import Definitions.hex_8a.hex_99.Def_Formalism_GL3MeanSquares_ZeroFreeRegionGl2PrimeChoiceResults
import Definitions.hex_b1.hex_4f.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_CongruenceSubgroupTorsionFree
import Definitions.hex_a2.hex_ad.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_NoExceptionalOfNoRealZero
import Definitions.hex_f1.hex_08.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_PrimePairOfBoxAndWeakMeanSquareHypotheses
import Definitions.hex_26.hex_fa.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_BoxCountOfZeroDensity
import Definitions.hex_ad.hex_83.Def_Formalism_LocalToGlobal_GlobalTheory_GL2_Statement
import Definitions.hex_3e.hex_63.Def_Formalism_LocalToGlobal_GlobalTheory_AnalyticConclusionOfProp25
import Theorems.hex_5c.hex_a7.Thm_Formalism_L2_GlobalTheoryTheory_MergeGL2_mertens3
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.MergeGL2
open Formalism.LFunctionChainParameters Formalism.HermitianLattices
open ArithmeticFunction Finset
namespace Formalism.L2.GlobalTheoryTheory.MergeGL2
theorem _root_.solution {ε C x₀ : ℝ} (hε1 : ε ≤ 1) (h : ZeroFreeRegionGL2.BoxTailHyp ε C x₀) :
    ZeroFreeRegionGL2.BoxTailHyp ε CVal0 (max x₀ 3) := by
  intro x Q N _ χ hx hQlo hQhi hχ hgood
  obtain ⟨hfirst, _⟩ := h x Q N χ (le_trans (le_max_left _ _) hx) hQlo hQhi hχ hgood
  refine ⟨hfirst, ?_⟩
  have hx3 : 3 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  set z : ℝ := x ^ 400 with hz
  set P : ℂ := ∑ n ∈ Icc 1 ⌊z⌋₊, ((Λ n : ℝ) : ℂ) * χ (n : ZMod N) / (n : ℂ) with hP
  have htail : ZeroFreeRegionGL2.tailL χ z = -ZeroFreeRegionGL2.logDerivLAtOne χ - P := rfl
  have hz2 : 2 ≤ z := by
    have : (3 : ℝ) ≤ z := by
      rw [hz]
      calc (3 : ℝ) ≤ x := hx3
        _ ≤ x ^ 400 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hPle : ‖P‖ ≤ 3 * (Real.log 4 + 4) * Real.log z := by
    refine le_trans (norm_sum_le _ _) (le_trans ?_ (mertens3 z hz2))
    refine Finset.sum_le_sum (fun n hn => ?_)
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_natCast,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have hχn : ‖χ (n : ZMod N)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    have hΛ : 0 ≤ (Λ n : ℝ) := ArithmeticFunction.vonMangoldt_nonneg
    gcongr
    calc (Λ n : ℝ) * ‖χ (n : ZMod N)‖ ≤ (Λ n : ℝ) * 1 := by gcongr
      _ = Λ n := mul_one _
  have hlogz : Real.log z = 400 * Real.log x := by
    rw [hz, Real.log_pow]; norm_num
  have htail1 : ‖-ZeroFreeRegionGL2.logDerivLAtOne χ - P‖ ≤ 1 := by
    have h2 : x * ‖-ZeroFreeRegionGL2.logDerivLAtOne χ - P‖ ≤ x ^ ε := by
      have := hfirst
      rw [htail, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0.le] at this
      exact this
    have h3 : x ^ ε ≤ x := by
      calc x ^ ε ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hε1
        _ = x := Real.rpow_one x
    have h4 : x * ‖-ZeroFreeRegionGL2.logDerivLAtOne χ - P‖ ≤ x * 1 := by linarith
    exact le_of_mul_le_mul_left h4 hx0
  have hlogx : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    linarith [Real.exp_one_lt_d9]
  rw [← norm_neg]
  calc ‖-ZeroFreeRegionGL2.logDerivLAtOne χ‖ = ‖P + (-ZeroFreeRegionGL2.logDerivLAtOne χ - P)‖ := by ring_nf
    _ ≤ ‖P‖ + ‖-ZeroFreeRegionGL2.logDerivLAtOne χ - P‖ := norm_add_le _ _
    _ ≤ 3 * (Real.log 4 + 4) * (400 * Real.log x) + 1 := by rw [← hlogz]; linarith
    _ ≤ CVal0 * Real.log x := by unfold CVal0; nlinarith
end Formalism.L2.GlobalTheoryTheory.MergeGL2
