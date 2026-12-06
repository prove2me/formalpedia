-- Prove2me | Theorems.hex_42.hex_50.Thm_PvsNP_nilpotent_ideal_truncates_ordered_perturbation_products
-- name    : PvsNP.nilpotent_ideal_truncates_ordered_perturbation_products
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T19:55:23.148277+00:00
-- url     : https://prove2.me/theorems/425083ed-3455-506b-97e2-88d8380282d3
-- title:
--   Ordered products truncate corrections in a nilpotent ideal
-- statement:
--   Let a nilpotent two-sided ideal of a semiring have zero power at index h. Given an ordered list of pairs consisting of a baseline factor and a correction in that ideal, multiply the sums pairwise in the original order. Expand by choosing one factor per pair and retain only the words with fewer than h corrections. The sum of the products of those retained words equals the original product. Baseline factors are arbitrary and repeated pairs still contribute according to their positions.
-- source:
--   Distributive expansion of ordered products and the multiplicative ideal-power filtration.

import Mathlib

theorem PvsNP.nilpotent_ideal_truncates_ordered_perturbation_products {S : Type} [Semiring S] (errors : Ideal S) [errors.IsTwoSided]
    (vanishAt : ℕ) (nilpotent : errors ^ vanishAt = ⊥)
    (pairs : List (S × S)) (each : ∀ pair ∈ pairs, pair.2 ∈ errors) :
    let choices := pairs.foldr
      (fun pair tails => tails.map ((false, pair.1) :: ·) ++
        tails.map ((true, pair.2) :: ·)) ([[]] : List (List (Bool × S)))
    (pairs.map (fun pair => pair.1 + pair.2)).prod =
      ((choices.filter fun word => decide (word.countP Prod.fst < vanishAt)).map
        (fun word => (word.map Prod.snd).prod)).sum := by
  sorry
