-- Prove2me | Theorems.hex_15.hex_47.Thm_GlobalTheory_CompanionTheory_AdjSum_det_add_ones_field
-- name    : GlobalTheory.CompanionTheory.AdjSum.det_add_ones_field
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:53:26.209454+00:00
-- url     : https://prove2.me/theorems/15476280-4479-5d87-8ec3-6acb2a0bce80
-- title:
--   Adj Sum: det add ones field
-- statement:
--   The Adj Sum construction uses the det add ones field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetAddOnesField.lean#L13-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetAddOnesField.lean#L13-L32

import Mathlib
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_f7.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CapelliOperatorOnUnitaryCoefficientEqDerived
import Definitions.hex_94.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetAddOnesField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdjSum
open Matrix Polynomial

theorem GlobalTheory.CompanionTheory.AdjSum.det_add_ones_field {K : Type*} [Field K] {n : ℕ} (B : Matrix (Fin n) (Fin n) K)
    (hB : B.det ≠ 0) :
    (B + Matrix.of fun _ _ => (1 : K)).det = B.det + ∑ a, ∑ b, B.adjugate a b := by sorry
