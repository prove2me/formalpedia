-- Prove2me | Theorems.hex_2d.hex_a6.Thm_ChenCapacityTerminals_Exact_Arb_two_phase_threshold_test
-- name    : ChenCapacityTerminals.Exact.Arb.two_phase_threshold_test
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:37:43.44878+00:00
-- url     : https://prove2.me/theorems/2da6e791-806f-5df8-ac3c-026314a0eab5
-- title:
--   Corollary 5.1 threshold test: $\Gamma_f>q$ iff no integral assignment, or its directed network has rooted value $<q$
-- statement:
--   This is the correctness of the two-phase threshold test in the proof of Corollary 5.1, which follows the reduction of [CFL+25]. The first phase distributes edge weights to endpoints by a fixed-pair flow: "If some source arc cannot be saturated, a cut in this network gives a vertex set $U$ with $c(E[U])>q|U|$, and thus $\Gamma_f>q$." The second phase directs the shares: "A singleton has value $q$, so the rooted minimum is strictly less than $q$ exactly when $\Gamma_f>q$." The proof also requires: "After clearing the denominator, choose an integral maximum flow in the assignment network."
--
--   Let a loopless undirected multigraph have edges $e$ with endpoints $x(e)\ne y(e)$ and nonnegative **integer** weights $c_e$, and let $q\ge0$ be an integer. Its fractional arboricity exceeds $q$ when some $U$ with $|U|\ge2$ has
--   $$\frac{c(E[U])}{|U|-1}>q .$$
--   - An **integral assignment** gives each edge integer shares $a_e\in[0,c_e]$ to $x(e)$ and $c_e-a_e$ to $y(e)$, with every vertex load at most $q$.
--   - Given an assignment, the **second-phase network** directs each share to its endpoint from the other endpoint and adds a root arc of weight $q-(\text{load of }v)$ into each vertex $v$.
--
--   Then:
--   1. $\Gamma_f>q$ holds if and only if either no integral assignment exists, or some integral assignment exists whose second-phase network has a nonempty rooted sink side of value less than $q$;
--   2. for **every** integral assignment, its second-phase network has a nonempty rooted side of value less than $q$ if and only if $\Gamma_f>q$.
--
--   **Formalization Note.** The value of a rooted side $U$ is written explicitly: root arcs $\sum_{v\in U}(q-\text{load}(v))$ plus the shares entering $U$ along edges with exactly one endpoint in $U$.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 5, proof of Corollary 5.1 (threshold test of [CFL+25]): assignment network, directed share network, 'the rooted minimum is strictly less than q exactly when Gamma_f > q', integral maximum flow after clearing the denominator.

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

open Finset

namespace ChenCapacityTerminals.Exact.Arb

theorem two_phase_threshold_test {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (x y : E → V) (c : E → ℝ) (hc : ∀ e, 0 ≤ c e) (hloop : ∀ e, x e ≠ y e)
    (q : ℝ) (hq : 0 ≤ q) (hcZ : ∀ e, ∃ n : ℤ, c e = n) (hqZ : ∃ n : ℤ, q = n) :
    -- an integral assignment: shares a e to x e and c e - a e to y e, every load at most q
    let feasible : (E → ℝ) → Prop := fun a =>
      (∀ e, 0 ≤ a e ∧ a e ≤ c e ∧ ∃ n : ℤ, a e = n) ∧
        ∀ v, (univ.filter fun e => x e = v).sum a +
          (univ.filter fun e => y e = v).sum (fun e => c e - a e) ≤ q
    -- the directed network of the second phase has a nonempty rooted side of value below q
    let low : (E → ℝ) → Prop := fun a =>
      ∃ U : Finset V, U.Nonempty ∧
        ((U.sum fun v => q - univ.sum fun e =>
            (if x e = v then a e else 0) + (if y e = v then c e - a e else 0)) +
          (univ.sum fun e => if y e ∉ U ∧ x e ∈ U then a e else 0) +
          (univ.sum fun e => if x e ∉ U ∧ y e ∈ U then c e - a e else 0)) < q
    -- the fractional arboricity exceeds q iff the first phase is infeasible, or an integral
    -- assignment exists and the rooted minimum of the second phase is below q ...
    ((∃ U : Finset V, 2 ≤ U.card ∧
      q < (univ.sum fun e => if x e ∈ U ∧ y e ∈ U then c e else 0) / ((U.card : ℝ) - 1)) ↔
      ((¬ ∃ a, feasible a) ∨ ∃ a, feasible a ∧ low a)) ∧
    -- ... and for every integral assignment the second phase decides the threshold
    ∀ a, feasible a → (low a ↔ ∃ U : Finset V, 2 ≤ U.card ∧
      q < (univ.sum fun e => if x e ∈ U ∧ y e ∈ U then c e else 0) / ((U.card : ℝ) - 1)) := by sorry

end ChenCapacityTerminals.Exact.Arb
