-- Prove2me | Theorems.hex_22.hex_57.Thm_GlobalTheory_T_siegelGaussian_pair_standardGaussian
-- name    : GlobalTheory.T.siegelGaussian_pair_standardGaussian
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T20:57:47.540345+00:00
-- url     : https://prove2.me/theorems/2257ea3e-99e8-445b-b845-20d9f80882f0
-- title:
--   T: siegel Gaussian pair standard Gaussian
-- statement:
--   The T construction uses the siegel Gaussian pair standard Gaussian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelGaussianPairStandardGaussianStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelGaussianPairStandardGaussianStatement.lean#L9-L10

import Mathlib
import Definitions.hex_9e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelGaussianPairStandardGaussian
import Definitions.hex_65.hex_fd.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_MetaplecticRepresentation
import Definitions.hex_01.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IteratedLineDerivMemWeylAlg
import Definitions.hex_a6.hex_03.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsEqTransposeMulDiagonalMul
import Definitions.hex_95.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelGaussianPairStandardGaussianStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Complex GlobalTheory.RealWeil
open scoped Real SchwartzMap ComplexConjugate
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.siegelGaussian_pair_standardGaussian : ∀ (l : Type) [Fintype l] [DecidableEq l] (τ : Matrix l l ℂ) (c : ℂ), GlobalTheory.IsSiegel τ → (∫ x : l → ℝ, c * cexp (π * I * ((fun i => (x i : ℂ)) ⬝ᵥ τ *ᵥ fun i => (x i : ℂ))) * conj (cexp (-π * ((x ⬝ᵥ x : ℝ) : ℂ)))) ^ 2 * (1 - I • τ).det = c ^ 2 := by sorry
