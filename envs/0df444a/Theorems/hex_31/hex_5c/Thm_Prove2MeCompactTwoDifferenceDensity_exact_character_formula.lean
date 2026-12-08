-- Prove2me | Theorems.hex_31.hex_5c.Thm_Prove2MeCompactTwoDifferenceDensity_exact_character_formula
-- name    : Prove2MeCompactTwoDifferenceDensity.exact_character_formula
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T03:43:20.48837+00:00
-- url     : https://prove2.me/theorems/315c41d1-0fee-57e8-9e77-8444af901fd7
-- title:
--   Measure supremum equals the character supremum
-- statement:
--   For any compact Hausdorff abelian group with Haar probability μ and any a,b, the supremum of the measures of measurable subsets avoiding both differences equals the supremum over continuous characters χ of min(‖χ(a)‖,‖χ(b)‖), using the circle norm. [Original source](https://arxiv.org/abs/2408.09301) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/two-difference-motzkin/PROOF.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/MotzkinCompact.lean)
-- source:
--   Candela, Chamizo and Córdoba, On sets with missing differences in compact abelian groups, Problem 1.1, two forbidden differences, https://arxiv.org/abs/2408.09301

import Definitions.hex_fb.hex_8e.Def_Prove2MeCompactTwoDifferenceDensity

open Prove2MeCompactTwoDifferenceDensity

open scoped BigOperators

theorem Prove2MeCompactTwoDifferenceDensity.exact_character_formula (G : Type*) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : MeasureTheory.Measure G) [MeasureTheory.IsProbabilityMeasure μ]
    [MeasureTheory.Measure.IsAddLeftInvariant μ] (a b : G) :
    motzkin μ a b = characterValue a b := by sorry
