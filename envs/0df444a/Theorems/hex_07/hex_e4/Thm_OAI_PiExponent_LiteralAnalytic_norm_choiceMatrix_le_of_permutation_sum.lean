-- Prove2me | Theorems.hex_07.hex_e4.Thm_OAI_PiExponent_LiteralAnalytic_norm_choiceMatrix_le_of_permutation_sum
-- name    : OAI.PiExponent.LiteralAnalytic.norm_choiceMatrix_le_of_permutation_sum
-- status  : Open
-- author  : @Eyal1990
-- created : 2026-10-13T10:26:23.544849+00:00
-- url     : https://prove2.me/theorems/07e436f6-d6ee-44a1-a6e7-0c0d1c11fdc2
-- title:
--   Collision estimate for the choice-matrix permutation sum
-- statement:
--   Bound the absolute permutation expansion of the choice-matrix determinant using the multiplicity-square collision penalty, holomorphic-error term, and explicit logarithmic remainder contributions. Together with the generic determinant inequality, this yields the target after rewriting the remainder definition.
-- source:
--   https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/NumberTheory/PiExponent/Analysis/LiteralAnalyticSummand.lean#L177-L199

import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.Log
import Definitions.hex_9e.hex_7c.Def_OAI_NumberTheory_PiExponent_Analysis_CollisionCombinatorics_Multiplicity
import Definitions.hex_04.hex_00.Def_OAI_NumberTheory_PiExponent_Analysis_AnalyticAggregate_RemainderData
import Definitions.hex_73.hex_74.Def_OAI_NumberTheory_PiExponent_Approximation_RowTranslation_CoreData
import Definitions.hex_20.hex_a3.Def_OAI_NumberTheory_PiExponent_Analysis_LiteralAnalyticSummand_InterfaceData

open scoped BigOperators Topology
open Filter
open OAI.PiExponent OAI.PiExponent.LiteralAnalytic OAI.PiExponent.DeterminantContradiction

theorem OAI.PiExponent.LiteralAnalytic.norm_choiceMatrix_le_of_permutation_sum
    {nu : ℝ} (d : FixedData nu) {H : ℝ} (hH : 0 < H)
    (selection : Row d H → Column d H) (f : ChoiceFamily d H) :
    (∑ σ : Equiv.Perm (Row d H), ∏ r : Row d H,
        ‖choiceMatrix d selection f r (σ r)‖) ≤
      Real.exp
        (-(Real.log 2 / 4) *
          (∑ A : Transverse d H,
            (Collision.multiplicity Finset.univ (fun r => (f r).1) A : ℝ) ^ 2) +
          (actualRowCount d H : ℝ) *
            (H * d.holomorphicError + Real.log (actualRowCount d H : ℝ) +
              Real.log 2 / 4 - Real.log (1 - Collision.collisionRatio))) := by sorry
