-- Prove2me | Theorems.hex_17.hex_78.Thm_P2M_Formalism_MainNotions_ShortIntervalPrimes_kronSym_eq_jacobi__c0a31f3d254a
-- name    : P2M_Formalism_MainNotions_ShortIntervalPrimes_kronSym_eq_jacobi__c0a31f3d254a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:03:47.011053+00:00
-- url     : https://prove2.me/theorems/17788a6e-3735-5d14-a231-9ea4bcd74219
-- title:
--   P2 M Formalism Main Notions Short Interval Primes kron Sym eq jacobi  c0a31f3d254a: P2 M Formalism Main Notions Short Interval Primes kron Sym eq jacobi  c0a31f3d254a
-- statement:
--   The P2 M Formalism Main Notions Short Interval Primes kron Sym eq jacobi  c0a31f3d254a construction uses the P2 M Formalism Main Notions Short Interval Primes kron Sym eq jacobi  c0a31f3d254a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/FirstClaimLemmaTwoFourOfLemmaTwoThree.lean#L2676-L2688
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/FirstClaimLemmaTwoFourOfLemmaTwoThree.lean#L2676-L2688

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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Filter Topology DirichletCharacter

theorem P2M_Formalism_MainNotions_ShortIntervalPrimes_kronSym_eq_jacobi__c0a31f3d254a (q n : ℕ) (hq : q % 4 = 3) (hn : n ≠ 0) :
    kronSym (-(q : ℤ)) n = jacobiSym (n : ℤ) q := by sorry

alias «Formalism».«MainNotions».«ShortIntervalPrimes».«kronSym_eq_jacobi'» := P2M_Formalism_MainNotions_ShortIntervalPrimes_kronSym_eq_jacobi__c0a31f3d254a
