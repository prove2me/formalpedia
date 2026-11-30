-- Prove2me | Theorems.hex_21.hex_21.Thm_ChenCapacityTerminals_Exact_Sched_good_dyadic_guess_exists
-- name    : ChenCapacityTerminals.Exact.Sched.good_dyadic_guess_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:58:48.427069+00:00
-- url     : https://prove2.me/theorems/2121bb75-7f75-5d37-af99-3d9dd7f8af98
-- title:
--   Section 4 schedule: with integer capacities and $\lambda>0$, one dyadic guess has $L\le\lambda<2L$
-- statement:
--   This is the scale selection in the schedule of Section 4 of the source, on the mission's networks: "If reachability returns a zero cut, stop. Otherwise try all integral powers of two $L$ starting at one and ending at the first power at least the total positive capacity. One guess has $L\le\lambda<2L$."
--
--   Let $G$ be a valid directed multigraph with nonnegative integer capacities, root $r$ and total capacity $c(E)=\sum_e c_e$. Let $S$ be an optimal rooted sink side with positive value $\lambda=f(S)>0$. Then:
--   1. $\lambda$ is a positive integer;
--   2. $\lambda\le c(E)$;
--   3. there is $i\ge0$ such that the guess $L=2^i$ satisfies
--   $$
--   L\le\lambda<2L\qquad\text{and}\qquad L\le c(E),
--   $$
--   so $L$ is one of the powers of two tried by the schedule.
--
--   **Formalization Note.** Optimality is the mission predicate `OptimalRoot`, and $c(E)$ is the sum of the capacities of all arc records of `G.arcs`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4, 'The schedule': 'try all integral powers of two L starting at one and ending at the first power at least the total positive capacity. One guess has L <= lambda < 2L.'

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Sched

theorem good_dyadic_guess_exists (G : Network) (hV : G.Valid) (hZ : ∀ e ∈ G.arcs, ∃ n : ℤ, e.capacity = n)
    (r : ℕ) (S : Finset ℕ) (hS : OptimalRoot G r S) (hpos : 0 < cut G S) :
    -- λ = f(S) is a positive integer ...
    (∃ n : ℕ, 1 ≤ n ∧ cut G S = n) ∧
    -- ... at most the total capacity, and one dyadic guess L = 2^i ≤ total capacity
    -- satisfies L ≤ λ < 2L
    cut G S ≤ (G.arcs.map fun e => e.capacity).sum ∧
    ∃ i : ℕ, (2 : ℝ) ^ i ≤ cut G S ∧ cut G S < 2 * 2 ^ i ∧
      (2 : ℝ) ^ i ≤ (G.arcs.map fun e => e.capacity).sum := by sorry

end ChenCapacityTerminals.Exact.Sched
