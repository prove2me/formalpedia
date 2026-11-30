-- Prove2me | solution 1 for Formalism.MainNotions.ShortIntervalPrimes.l21b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:59:23.952015+00:00
-- url     : https://prove2.me/submissions/abc2ba6c-37ad-46cf-a32c-0872961cd9da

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
import Theorems.hex_b3.hex_fd.Thm_Formalism_MainNotions_ShortIntervalPrimes_Br_gChi_ne
import Theorems.hex_0c.hex_8c.Thm_Formalism_MainNotions_ShortIntervalPrimes_Br_Fc_eq_Gchi
import Theorems.hex_85.hex_84.Thm_Formalism_MainNotions_ShortIntervalPrimes_Br_series_aChi
import Theorems.hex_f4.hex_2c.Thm_Formalism_HermitianLattices_GL2PrimeSums_weighted_sum_tendsto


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
theorem _root_.solution {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (x : ℝ) (hx : 1 ≤ x) :
    Tendsto (fun M : ℕ => ∑ n ∈ Finset.Icc 1 M, (cn x n : ℂ) * χ (n : ZMod N)) atTop
      (𝓝 (-(gChi χ x))) := by
  have h := Formalism.HermitianLattices.GL2PrimeSums.weighted_sum_tendsto (aChi χ) (-(logDerivativeAtOne χ)) (series_aChi hχ) x hx
  rw [gChi_ne hχ, Fc_eq_Gchi]
  refine h.congr ?_
  intro M
  apply Finset.sum_congr rfl
  intro n _
  unfold aChi cn
  push_cast; ring
end Formalism.MainNotions.ShortIntervalPrimes
