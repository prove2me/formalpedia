-- Prove2me | Theorems.hex_2c.hex_02.Thm_Tao2026ADMM_step_unique
-- name    : Tao2026ADMM.step_unique
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T20:26:35.224635+00:00
-- url     : https://prove2.me/theorems/2c025929-a70a-5f0e-8a6c-96722fb81503
-- title:
--   Strong convexity step: the optimality condition gives the unique subproblem minimizer
-- statement:
--   If z - beta (xs + y) is a subgradient of theta at xs and beta > 0, then xs minimizes xObj theta beta y z and is its only minimizer.
-- source:
--   Min Tao, Short periodic counterexamples for multiplier-relaxed ADMM, arXiv:2612.20876 (2026), Proof of Proposition 3.2

import Definitions.hex_07.hex_78.Def_Tao2026ADMM_Defs
import Mathlib

namespace Tao2026ADMM

open scoped RealInnerProductSpace
open Filter Topology

theorem step_unique {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θ : E → ℝ) {β : ℝ} (hβ : 0 < β) (y z xs : E)
    (h : IsSubgradient θ xs (z - β • (xs + y))) :
    IsMinOn (xObj θ β y z) Set.univ xs ∧
      ∀ x', IsMinOn (xObj θ β y z) Set.univ x' → x' = xs := by
  sorry

end Tao2026ADMM
