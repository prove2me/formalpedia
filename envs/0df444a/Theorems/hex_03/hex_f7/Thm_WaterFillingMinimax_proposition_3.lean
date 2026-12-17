-- Prove2me | Theorems.hex_03.hex_f7.Thm_WaterFillingMinimax_proposition_3
-- name    : WaterFillingMinimax.proposition_3
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:25:46.898859+00:00
-- url     : https://prove2.me/theorems/03f7dfcd-b719-50ad-82f5-44b2cc5b5887
-- title:
--   Proposition 3 — Algorithm 1 preserves feasibility of the hindsight allocation, re-indexed by $\sigma$
-- statement:
--   Let $E\in\mathcal E_{n,m,q}$, let $\tilde E$ be the output of Algorithm 1 and $\sigma$ the permutation of Step 2. For every feasible allocation $(x_t)_{t\in[m]}$ of $E$ (in particular the optimal hindsight allocation $(x^*_t)$), the allocation $\tilde x_t=x_{\sigma^{-1}(t)}$ is feasible on $\tilde E$.
--
--   Differences from the source:
--   - generalization: the optimal hindsight allocation (x*_t) of E → every feasible allocation x of E; reason: the proof (p. 33) only uses that every edge (i,t) of E reappears as (i, σ(t)) in Ẽ; specializes to x* (a feasible allocation with Σ x*_t = OPT(E))
--   - encoding: offline nodes [n], online nodes t ∈ [m] (1-based) → Fin n, Fin m (0-based); reason: Lean indexing convention; same instances
--   - encoding: E ∈ E_{n,m,q}: N_t ⊆ [n], q_t > 0, Σ_t q_t = q → InSeqClass: additionally N_t ≠ ∅; reason: Δ(N_t, q_t) = ∅ when N_t = ∅ and q_t > 0, so such a node is unplayable (Observation 1 assumes N ≠ ∅); excludes no playable sequence
-- source:
--   Banerjee, Deo-Campo Vuong and Kleinberg, Water-Filling is Universally Minimax Optimal, arXiv:2603.26893v1, Proposition 3, p. 15

import Mathlib
import Definitions.hex_1a.hex_6d.Def_WaterFillingMinimax_Algorithms

open Finset RetailVariety.Fashion

namespace WaterFillingMinimax

/-- **Proposition 3** (Algorithm 1 Preserves `OPT(E)`; Banerjee, Deo-Campo Vuong and Kleinberg,
*Water-Filling is Universally Minimax Optimal*, arXiv:2603.26893v1, Proposition 3, p. 15).
Let `E ∈ E_{n,m,q}`, let `Ẽ` be the output of Algorithm 1 and `σ` the permutation of Step 2. Then
for the optimal hindsight allocation `(x*_t)` of `E`, the allocation `x̃_t = x*_{σ⁻¹(t)}` is
feasible on `Ẽ`.

Formalization Note: stated for every feasible allocation `x` of `E` (generalization: the printed
scope is a feasible allocation with `Σ_t x*_t = OPT(E)`; the proof on p. 33 never uses
optimality). `alg1SigmaInv E` is the `σ⁻¹` of Step 2 (computed from the heights of `E^{(1)}`). -/
theorem proposition_3 {n m : ℕ} {q : ℝ} (E : Fin m → Request n) (hE : E ∈ seqClass n m q)
    (x : Fin m → Fin n → ℝ) (hx : FeasibleAlloc E x) :
    FeasibleAlloc (alg1 E) (fun t => x (alg1SigmaInv E t)) := by sorry

end WaterFillingMinimax
