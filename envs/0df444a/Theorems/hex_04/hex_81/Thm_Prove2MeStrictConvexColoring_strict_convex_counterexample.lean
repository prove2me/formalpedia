-- Prove2me | Theorems.hex_04.hex_81.Thm_Prove2MeStrictConvexColoring_strict_convex_counterexample
-- name    : Prove2MeStrictConvexColoring.strict_convex_counterexample
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T04:56:26.553017+00:00
-- url     : https://prove2.me/theorems/04812bca-4d43-5783-8f8f-81d4e0ad12d6
-- title:
--   A bounded countable configuration with no polychromatic coloring
-- statement:
--   There exist a strictly convex norm on real five-space and an injectively enumerated bounded sequence of points such that every natural-number coloring has a distance-preserving copy of that sequence whose image omits some natural-number color. [Original source](https://doi.org/10.1007/s00454-024-00702-5) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/frankl-geher-sagdeev-toth-strict-convexity/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/frankl-geher-sagdeev-toth-strict-convexity/AUDIT.md)
-- source:
--   Frankl–Gehér–Sagdeev–Tóth, question after Theorem 2.1 and §3.2, https://doi.org/10.1007/s00454-024-00702-5

import Definitions.hex_68.hex_bd.Def_Prove2MeStrictConvexColoring

open Prove2MeStrictConvexColoring

open scoped BigOperators

theorem Prove2MeStrictConvexColoring.strict_convex_counterexample :
    ∃ (norm : Point → ℝ) (x : ℕ → Point),
      StrictNorm norm ∧ Function.Injective x ∧ (∃ R : ℝ, ∀ i, norm (x i) ≤ R) ∧
      ∀ c : Point → ℕ, ∃ (y : ℕ → Point) (k : ℕ),
        (∀ i j, norm (y i - y j) = norm (x i - x j)) ∧ (∀ i, c (y i) ≠ k) := by sorry
