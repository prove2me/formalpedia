-- Prove2me | Theorems.hex_36.hex_35.Thm_Aliev2026_smoothness_problem_negative
-- name    : Aliev2026.smoothness_problem_negative
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T08:06:35.187064+00:00
-- url     : https://prove2.me/theorems/36355073-57a5-526d-b76b-3410fd9405f0
-- title:
--   The smoothness problem has a negative answer
-- statement:
--   There are seven reals t_1, ..., t_7 algebraically independent over Q such that x2^2 is a sum of ridge functions along (1, t_k, t_k^2) whose profiles are continuous at no point, while x2^2 is not a sum of C^1 ridge functions along the same directions.
-- source:
--   R. A. Aliev, A Counterexample to a Smoothness Problem for Sums of Ridge Functions, arXiv:2612.10456v1 (2026), Abstract and Section 3

import Definitions.hex_7d.hex_41.Def_Aliev2026_Defs
import Mathlib

namespace Aliev2026

theorem smoothness_problem_negative :
    ∃ t : Fin 7 → ℝ, AlgebraicIndependent ℚ t ∧
      IsRidgeSum t (fun g => ∀ u, ¬ ContinuousAt g u) target ∧
      ¬ IsRidgeSum t (fun g => ContDiff ℝ 1 g) target := by sorry

end Aliev2026
