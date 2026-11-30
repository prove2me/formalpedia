-- Prove2me | Theorems.hex_04.hex_4d.Thm_Formalism_MainNotions_ShortIntervalPrimes_realClass_core
-- name    : Formalism.MainNotions.ShortIntervalPrimes.realClass_core
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:10:28.189322+00:00
-- url     : https://prove2.me/theorems/044d6bf7-ab15-5d41-86d1-7f07f79ba295
-- title:
--   Short Interval Primes: real Class core
-- statement:
--   The Short Interval Primes construction uses the real Class core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/FirstClaimLemmaTwoFourOfLemmaTwoThree.lean#L2909-L2985
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/FirstClaimLemmaTwoFourOfLemmaTwoThree.lean#L2909-L2985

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

theorem Formalism.MainNotions.ShortIntervalPrimes.realClass_core (e : ℕ) (he : 1 ≤ e) {q d : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3) (hd : d.Prime)
    (hd4 : d % 4 = 3) {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hp : χ.IsPrimitive) (hreal : IsRealChar χ)
    (i : Fin 4) (ξ : DirichletCharacter ℂ (2 ^ (e + 2))) (hev : ξ.Even)
    (hv : ∀ a : ℕ, a.Coprime (2 ^ (e + 2) * q * d) → χ (a : ZMod N) = chi0 q d i a * ξ (a : ZMod (2 ^ (e + 2)))) :
    N ≤ 8 ∨ Induces χ (psDir q) (8 * q * d) ∨ Induces χ (fun a => chi8 a * psDir q a) (8 * q * d) ∨
    Induces χ (chDir d) (8 * q * d) ∨ Induces χ (fun a => chi8 a * chDir d a) (8 * q * d) ∨
    Induces χ (fun a => chDir d a * psDir q a) (8 * q * d) ∨
    Induces χ (fun a => chi8 a * chDir d a * psDir q a) (8 * q * d) := by sorry
