-- Prove2me | Theorems.hex_04.hex_51.Thm_Formalism_HermitianLattices_Final_coset_kernel_results
-- name    : Formalism.HermitianLattices.Final.coset_kernel_results
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T11:41:32.264904+00:00
-- url     : https://prove2.me/theorems/045123a9-2464-455b-af86-8c2301966d5f
-- title:
--   Final: coset kernel results
-- statement:
--   The Final construction uses the coset kernel results property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GL3MeanSquares/PrimeOrderRamificationResults.lean#L8-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GL3MeanSquares/PrimeOrderRamificationResults.lean#L8-L60

import Definitions.hex_ce.hex_19.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ConditionIffDualEqFunctional
import Definitions.hex_5e.hex_91.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_FourierCommutesHeckeScalar
import Definitions.hex_03.hex_7b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_LengthQuotientBoundGeneral
import Definitions.hex_70.hex_69.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_LemmaCTwistRamified
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Final

theorem Formalism.HermitianLattices.Final.coset_kernel_results :
    Formalism.HermitianLattices.LocalLatticeBases.SumZeroLatticeSpanning ∧
    Formalism.HermitianLattices.LocalLatticeBases.SlopeTensorProductAdditive ∧
    Formalism.HermitianLattices.LocalLatticeBases.LemmaB'_avg ∧
    Formalism.HermitianLattices.LocalLatticeBases.LemmaB'_twist ∧
    Formalism.HermitianLattices.LocalLatticeBases.SupportCosetStructure ∧
    Formalism.HermitianLattices.LocalLatticeBases.LinearFormIntegralityOnSupport ∧
    Formalism.HermitianLattices.LocalLatticeBases.ExponentLossPerEmbedding ∧
    Formalism.HermitianLattices.LocalLatticeBases.IndicatorKernelSum ∧
    Formalism.HermitianLattices.LocalLatticeBases.NonintegralMatrixPreservesThirdOverlattice ∧
    Formalism.HermitianLattices.LocalLatticeBases.SupportVolumeIndex ∧
    Formalism.HermitianLattices.LocalLatticeBases.OddHalfShiftSignDichotomyBound ∧
    Formalism.HermitianLattices.LocalLatticeBases.HeckeKernelScalarInvariance ∧
    Formalism.HermitianLattices.LocalLatticeBases.HeckeProductCommutation ∧
    Formalism.HermitianLattices.LocalLatticeBases.LengthQuotientPowerInjective ∧
    Formalism.HermitianLattices.LocalLatticeBases.LengthQuotientTwistFormula ∧
    Formalism.HermitianLattices.LocalLatticeBases.ConsecutiveRatioPowerBound ∧
    Formalism.HermitianLattices.LocalLatticeBases.ExponentTotalBound ∧
    Formalism.HermitianLattices.LocalLatticeBases.KroneckerRootOfUnity ∧
    Formalism.HermitianLattices.LocalLatticeBases.InterlacingDegreeDifference ∧
    Formalism.HermitianLattices.LocalLatticeBases.KernelDimensionCount ∧
    Formalism.HermitianLattices.LocalLatticeBases.CharacterSumCancellation ∧
    Formalism.HermitianLattices.LocalLatticeBases.PrimitiveOrbitFunctionalUnique ∧
    Formalism.HermitianLattices.LocalLatticeBases.FourierCommutesHeckeScalar ∧
    Formalism.HermitianLattices.LocalLatticeBases.FourierTransformKernelSurjective ∧
    Formalism.HermitianLattices.LocalLatticeBases.QuotientLengthEmbeddingBound ∧
    Formalism.HermitianLattices.LocalLatticeBases.Joint_coef := by sorry
