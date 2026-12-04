-- Prove2me | Theorems.hex_06.hex_0b.Thm_GlobalTheory_CompanionTheory_DualVectorFamily_sum_mul_sq_le
-- name    : GlobalTheory.CompanionTheory.DualVectorFamily.sum_mul_sq_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:05:15.376822+00:00
-- url     : https://prove2.me/theorems/060b0fff-0703-566c-b20d-35e2a7dada62
-- title:
--   Dual Vector Family: sum mul sq le
-- statement:
--   The Dual Vector Family construction uses the sum mul sq le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumMulSqLe.lean#L12-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumMulSqLe.lean#L12-L26

import Mathlib
import Definitions.hex_de.hex_c2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_SFunOf
import Definitions.hex_8a.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumMulSqLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1 PositivityTheory.Rg.BcB.E1
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DualVectorFamily

theorem GlobalTheory.CompanionTheory.DualVectorFamily.sum_mul_sq_le {κ : Type} (s : Finset κ) (p q : κ → ℝ≥0∞) (t : ℝ≥0∞) (h : ∀ l ∈ s, q l ^ 2 ≤ t) :
    (∑ l ∈ s, p l * q l) ^ 2 ≤ (∑ l ∈ s, p l) ^ 2 * t := by sorry
