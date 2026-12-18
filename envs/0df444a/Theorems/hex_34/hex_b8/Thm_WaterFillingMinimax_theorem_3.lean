-- Prove2me | Theorems.hex_34.hex_b8.Thm_WaterFillingMinimax_theorem_3
-- name    : WaterFillingMinimax.theorem_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:27:00.315376+00:00
-- url     : https://prove2.me/theorems/34b8c2c4-8a8a-59e0-924a-c964f3c0b015
-- title:
--   Theorem 3 — worst-case sequences are complete upper triangular with nondecreasing quantities (corrected: offline nodes without neighbours)
-- statement:
--   Let $\tilde E\in\mathcal E^{\mathrm{nest}}_{n,m,q}$ and let $E'$ be the output of Algorithm 3: $N'_t=\{t,\dots,n\}$ and $q'_t=\mathrm{OPT}(\tilde E)^{\uparrow}(t)$ for $t\in[n]$. Then:
--   1. $E'$ is nested with $n$ online nodes, $N'_t=\{t,t+1,\dots,n\}$ and $q'_t\ge0$. If every offline node has a neighbour in $\tilde E$, then $E'\in\mathcal E^{\mathrm{nest}}_{n,n,q}$.
--   2. $q'_1\le\cdots\le q'_n$ and $\sum_t q'_t=q$.
--   3. $\mathrm{OPT}(\tilde E)\sim\mathrm{OPT}(E')$ and $\mathrm{WF}(\tilde E)\preceq\mathrm{WF}(E')$.
--
--   Differences from the source:
--   - correction: clause 1: E' ∈ E^nest_{n,n,q} for every Ẽ ∈ E^nest_{n,m,q} → E' nested, N'_t = {t,…,n}, q'_t ≥ 0 always; E' ∈ E^nest_{n,n,q} when every offline node has a neighbour in Ẽ (0 < μ̃_i for all i); reason: false as printed when k ≥ 1 offline nodes have no neighbour: OPT(Ẽ) then has k zero entries, so q'_1 = ⋯ = q'_k = 0 and E' ∉ E_{n,n,q} (quantities must be positive), e.g. n = 2, m = 1, Ẽ = (({1},1)) gives q' = (0,1); clauses 2 and 3 hold for every nested Ẽ (DISPROOF.md)
--   - encoding: sequences with q_t > 0 → the sequence type admits q_t ≥ 0 (zero-quantity nodes receive nothing from every feasible allocation); reason: needed to state the repaired clause; changes no instance with positive quantities
--   - encoding: offline nodes [n], online nodes t ∈ [m] (1-based) → Fin n, Fin m (0-based); reason: Lean indexing convention; same instances
--   - encoding: E ∈ E_{n,m,q}: N_t ⊆ [n], q_t > 0, Σ_t q_t = q → InSeqClass: additionally N_t ≠ ∅; reason: Δ(N_t, q_t) = ∅ when N_t = ∅ and q_t > 0, so such a node is unplayable (Observation 1 assumes N ≠ ∅); excludes no playable sequence
--   - encoding: majorization x ⪯ y on ℝⁿ_{≥0} (Definition 2) → published RetailVariety.Fashion.Majorized x y on ℝⁿ (sorting permutations, equal totals, top-k sums); reason: Definition 2 verbatim on ℝⁿ; every compared vector here is a nonnegative load vector
-- source:
--   Banerjee, Deo-Campo Vuong and Kleinberg, Water-Filling is Universally Minimax Optimal, arXiv:2603.26893v1, Theorem 3, p. 10

import Mathlib
import Definitions.hex_1a.hex_6d.Def_WaterFillingMinimax_Algorithms

open Finset RetailVariety.Fashion

namespace WaterFillingMinimax

/-- **Theorem 3** (Characterizing Adversarial Sequences; Banerjee, Deo-Campo Vuong and Kleinberg,
*Water-Filling is Universally Minimax Optimal*, arXiv:2603.26893v1, Theorem 3, p. 10;
Algorithm 3, p. 19), with the boundary repair for offline nodes without neighbours (corrected).
Given `Ẽ ∈ E^nest_{n,m,q}`, Algorithm 3 (`N'_t = {t, …, n}`, `q'_t = OPT(Ẽ)↑(t)`) produces
`E' = ((N'_t, q'_t))_{t ∈ [n]}` with
1. `E'` nested with `n` online nodes and `N'_t = {t, t+1, …, n}` (complete upper triangular),
   and `E' ∈ E^nest_{n,n,q}` whenever every offline node has a neighbour in `Ẽ`;
2. `q'_1 ≤ ⋯ ≤ q'_n` and `Σ_t q'_t = q` (nondecreasing quantities);
3. `OPT(Ẽ) ∼ OPT(E')` and `WF(Ẽ) ⪯ WF(E')`.

Formalization Note (correction): the printed clause 1 asserts `E' ∈ E^nest_{n,n,q}`
unconditionally. When `k ≥ 1` offline nodes have no neighbour in `Ẽ`, `OPT(Ẽ)` has `k` zero
entries, so `q'_1 = ⋯ = q'_k = 0` and `E' ∉ E_{n,n,q}` (quantities must be positive); no sequence
with positive quantities and `N'_t = {t, …, n}` has `OPT ∼ OPT(Ẽ)` then. The Lean statement keeps
every other clause for every nested `Ẽ`, gives the structural part of clause 1 (nested,
`N'_t = {t,…,n}`, `q'_t ≥ 0`) always, and `E' ∈ E^nest_{n,n,q}` under "every offline node has a
neighbour" (`0 < lastNbr Ẽ i` for all `i`). Zero-quantity nodes receive nothing from water-filling
and from every feasible allocation. -/
theorem theorem_3 {n m : ℕ} {q : ℝ} (Et : Fin m → Request n) (hEt : Et ∈ nestClass n m q) :
    (IsNested (alg3 Et) ∧ (∀ t : Fin n, (alg3 Et t).N = univ.filter (fun i => t ≤ i)) ∧
      (∀ t : Fin n, 0 ≤ (alg3 Et t).q) ∧
      ((∀ i : Fin n, 0 < lastNbr Et i) → alg3 Et ∈ nestClass n n q)) ∧
    (Monotone (fun t : Fin n => (alg3 Et t).q) ∧ ∑ t, (alg3 Et t).q = q) ∧
    (MajEquiv (OPT Et) (OPT (alg3 Et)) ∧ Majorized (WF Et) (WF (alg3 Et))) := by sorry

end WaterFillingMinimax
