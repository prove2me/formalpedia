-- Prove2me | solution 1 for Formalism.MainNotions.ShortIntervalPrimes.coprime_of_coprimeTo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:59:18.693431+00:00
-- url     : https://prove2.me/submissions/e1706f4a-92e8-4e08-ae4a-f5495de730b0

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
import Theorems.hex_b9.hex_23.Thm_Formalism_MainNotions_ShortIntervalPrimes_exists_int
import Theorems.hex_e7.hex_7f.Thm_Formalism_MainNotions_ShortIntervalPrimes_eq_idQ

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
open Br
local notation "OQ" => NumberField.RingOfIntegers ℚ
namespace Formalism.MainNotions.ShortIntervalPrimes
theorem _root_.solution {m : ℕ} {I : Ideal OQ} (h : CoprimeTo ℚ (idQ m) I) :
    Nat.Coprime (Ideal.absNorm I) m := by
  have e := eq_idQ I h.1
  have h2 := h.2
  rw [e] at h2
  unfold idQ at h2
  rw [← Ideal.isCoprime_iff_sup_eq, Ideal.isCoprime_span_singleton_iff] at h2
  obtain ⟨u, v, huv⟩ := h2
  obtain ⟨u', rfl⟩ := exists_int u
  obtain ⟨v', rfl⟩ := exists_int v
  rw [← Nat.isCoprime_iff_coprime]
  refine ⟨u', v', ?_⟩
  have : ((u' * (Ideal.absNorm I : ℤ) + v' * (m : ℤ) : ℤ) : OQ) = ((1 : ℤ) : OQ) := by
    push_cast; exact huv
  exact Int.cast_injective this
end Formalism.MainNotions.ShortIntervalPrimes
