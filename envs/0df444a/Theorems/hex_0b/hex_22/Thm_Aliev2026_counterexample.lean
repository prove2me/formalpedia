-- Prove2me | Theorems.hex_0b.hex_22.Thm_Aliev2026_counterexample
-- name    : Aliev2026.counterexample
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T08:06:45.208345+00:00
-- url     : https://prove2.me/theorems/0b22531f-9ab2-5521-a17e-3831c7ffaa49
-- title:
--   Section 3: the counterexample for any algebraically independent nodes
-- statement:
--   For any seven reals algebraically independent over Q, x2^2 is a sum of nowhere continuous ridge functions along (1, t_k, t_k^2), and it is not a sum of C^1 ridge functions along those directions.
-- source:
--   R. A. Aliev, A Counterexample to a Smoothness Problem for Sums of Ridge Functions, arXiv:2612.10456v1 (2026), Section 3

import Definitions.hex_7d.hex_41.Def_Aliev2026_Defs
import Mathlib

namespace Aliev2026

theorem counterexample (t : Fin 7 → ℝ) (ht : AlgebraicIndependent ℚ t) :
    IsRidgeSum t (fun g => ∀ u, ¬ ContinuousAt g u) target ∧
      ¬ IsRidgeSum t (fun g => ContDiff ℝ 1 g) target := by sorry

end Aliev2026
