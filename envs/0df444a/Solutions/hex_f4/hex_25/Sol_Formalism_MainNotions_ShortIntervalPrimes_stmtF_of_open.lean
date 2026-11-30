-- Prove2me | solution 1 for Formalism.MainNotions.ShortIntervalPrimes.stmtF_of_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:45:20.621406+00:00
-- url     : https://prove2.me/submissions/99a7af0b-dc69-49df-8ae7-952513828e05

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
import Theorems.hex_30.hex_c0.Thm_Formalism_MainNotions_ShortIntervalPrimes_lemma_two_four_family_of_chebyshev_Q4_means
import Theorems.hex_a0.hex_6f.Thm_Formalism_MainNotions_ShortIntervalPrimes_lemma_two_three_family_of_Q4_galois_bound
import Theorems.hex_4c.hex_70.Thm_Formalism_MainNotions_ShortIntervalPrimes_stmtF_of_rest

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
namespace Formalism.MainNotions.ShortIntervalPrimes
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
    (hK : ∀ x > 1, ∀ i : Fm.Ix x, GrBound (Fm.D x i).host.K)
    (hmu : ∃ C' c' : ℝ, 0 < C' ∧ 0 < c' ∧ ∃ x0 : ℝ, ∀ x ≥ x0, MuBound x eps C' c')
    (h5 : AdmF Fm → SlopeLossFamily Fm)
    (h7 : AdmF Fm → ∀ C c : ℝ, 0 < C → 0 < c →
      ∃ x0 : ℝ, 1 < x0 ∧ ∀ x ≥ x0, ∀ i : Fm.Ix x, division_rows_rational_lattice (Fm.D x i) x eps C c)
    (h8 : AdmF Fm → FamilyAuxiliaryPrimesBound Fm) : KudlaFamilyStatement Fm := by
  refine stmtF_of_rest Fm (fun hA => ?_)
  have hA' := hA
  obtain ⟨a1, -, -, -, -, -, -, a8, -, -, -⟩ := hA'
  exact ⟨lemma_two_three_family_of_Q4_galois_bound Fm a8 hK, lemma_two_four_family_of_chebyshev_Q4_means Fm a1 a8 hmu, h5 hA, h7 hA, h8 hA⟩
end Formalism.MainNotions.ShortIntervalPrimes
