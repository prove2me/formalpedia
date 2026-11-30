-- Prove2me | solution 1 for Formalism.MainNotions.ShortIntervalPrimes.zero_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:21:10.697153+00:00
-- url     : https://prove2.me/submissions/54cc3c97-ccfc-4834-8d5b-1ddd29545940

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
import Theorems.hex_09.hex_3d.Thm_Formalism_MainNotions_ShortIntervalPrimes_exceptional_zero_real_of_landau_page
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Filter Topology
namespace Formalism.MainNotions.ShortIntervalPrimes
theorem _root_.solution {Cq c : ℝ} (hc : 0 < c) (D : D7) (h6 : adm6 D Cq c) {Q : ℝ} (hQ3 : 3 ≤ Q) {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hg : GoodFor Q χ) {ρ : ℂ}
    (hz : DirichletCharacter.LFunction χ ρ = 0) :
    ρ.re ≤ 1 - min c (1 / 400) / Real.log (Q * (|ρ.im| + 3)) := by
  by_contra hh
  push Not at hh
  have hlog1 : 1 ≤ Real.log (Q * (|ρ.im| + 3)) := by
    rw [Real.le_log_iff_exp_le (by nlinarith [abs_nonneg ρ.im])]
    have := Real.exp_one_lt_d9
    nlinarith [abs_nonneg ρ.im]
  have hlogpos : 0 < Real.log (Q * (|ρ.im| + 3)) := by linarith
  have h1 : min c (1 / 400) / Real.log (Q * (|ρ.im| + 3)) ≤ c / Real.log (Q * (|ρ.im| + 3)) :=
    div_le_div_of_nonneg_right (min_le_left _ _) hlogpos.le
  have h1' : min c (1 / 400) / Real.log (Q * (|ρ.im| + 3)) ≤ 1 / 400 := by
    calc min c (1 / 400) / Real.log (Q * (|ρ.im| + 3)) ≤ min c (1 / 400) / 1 :=
          div_le_div_of_nonneg_left (lt_min hc (by norm_num)).le one_pos hlog1
      _ ≤ 1 / 400 := by rw [div_one]; exact min_le_right _ _
  have h := (exceptional_zero_real_of_landau_page hc D h6 hg.1 hg.2.2.1 (by linarith) hz (by linarith)).2
  have him : ρ.im = 0 := h.1
  rw [him, abs_zero, zero_add] at hh
  have hl1 : 1 ≤ Real.log (Q * 3) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    linarith
  have h2 : min c (1 / 400) / Real.log (Q * 3) ≤ 1 / 400 := by
    calc min c (1 / 400) / Real.log (Q * 3) ≤ min c (1 / 400) / 1 :=
          div_le_div_of_nonneg_left (lt_min hc (by norm_num)).le one_pos hl1
      _ ≤ 1 / 400 := by rw [div_one]; exact min_le_right _ _
  exact hg.2.2.2 ρ (by linarith) (by rw [him, abs_zero]; linarith) hz
end Formalism.MainNotions.ShortIntervalPrimes
