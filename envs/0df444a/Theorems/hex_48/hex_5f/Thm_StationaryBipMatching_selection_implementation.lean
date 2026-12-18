-- Prove2me | Theorems.hex_48.hex_5f.Thm_StationaryBipMatching_selection_implementation
-- name    : StationaryBipMatching.selection_implementation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:41:36.120592+00:00
-- url     : https://prove2.me/theorems/485f8088-6830-5d2f-bb55-c66cca151704
-- title:
--   Polynomial-time implementation of the Theorem 1.1 algorithm
-- statement:
--   Fix a rational $q$ with $0 < q < 1/10$. There is a real-RAM program $P$ that takes no parameters and makes each online decision within $C(m+k+|L|+1)^d$ steps. For every correct convex-optimisation oracle and every market $M$, there is an optimal solution $x$ of (TLPon) with the following three properties:
--
--   1. The policy of $P$ is admissible.
--   2. If $x$ is $(q,2q)$-vertex-weighted highly connected (Definition 3.6), the gain of $P$ equals the gain of Balanced Greedy (Algorithm 2) run with $x$ and parameters $(\varepsilon, \varepsilon') = (q, 2q)$:
--   $$\mathrm{Gain}(P) = \mathrm{Gain}(\mathrm{BG}_{x,q,2q}).$$
--   3. Otherwise, the gain of $P$ equals the gain of Correlated Proposals (Algorithm 1) run with $x$:
--   $$\mathrm{Gain}(P) = \mathrm{Gain}(\mathrm{ALG1}_x).$$
--
--   This is the algorithmic half of Theorem 1.1: solve the LP, test the VWHC condition, and dispatch to one of the two online algorithms.
-- source:
--   AmaniHamedani, Aouad, Pollner, Saberi, Improved Approximations for Stationary Bipartite Matching: Beyond Probabilistic Independence, arXiv:2411.08218v1, Theorem 1.1 (p. 3) and the case split of Section 3 (pp. 10-13); Algorithms 1 (p. 6) and 2 (p. 13)

import Definitions.hex_0a.hex_d9.Def_StationaryBipMatching_BalancedGreedy
import Definitions.hex_1c.hex_3a.Def_StationaryBipMatching_Proposals

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace StationaryBipMatching

open DynStochMatching.Reward

/-- The polynomial-time algorithm of Theorem 1.1 (p. 3, with the case split of Section 3): solve
(TLPon) optimally, test whether the solution is `(q, 2q)`-VWHC (Definition 3.4), and run Balanced
Greedy (Algorithm 2) with parameters `(q, 2q)` if it is, Correlated Proposals (Algorithm 1)
otherwise. -/
theorem selection_implementation (q : ℚ) (hq : 0 < q) (hq' : q < 1 / 10) :
    ∃ P : Program, IsPolyTimeMatching P (fun _ _ => 0) ∧
      ∀ (O : ConvexOracle) (m k : ℕ) (M : Market m k), ∃ x : LPSol m k,
        M.IsTLPonOptimal x ∧ admissible M.toInstance (programPolicy O P [] M) ∧
        (M.IsVWHC x q (2 * q) →
          M.gain (programPolicy O P [] M) = M.gain (rulePolicy M (M.bgRule x q (2 * q)))) ∧
        (¬ M.IsVWHC x q (2 * q) →
          M.gain (programPolicy O P [] M) = M.gain (M.alg1Policy x)) := by sorry

end StationaryBipMatching
