-- Prove2me | Theorems.hex_29.hex_4a.Thm_Golovanov2026ParallelSum_weighted_cycle_realization
-- name    : Golovanov2026ParallelSum.weighted_cycle_realization
-- status  : Proved
-- author  : @intro_user0204
-- created : 2026-12-11T15:14:38.344369+00:00
-- url     : https://prove2.me/theorems/294a451b-c342-5207-8be0-2ac31f539eea
-- title:
--   Weighted-cycle realization of nilpotent matrices (Theorem 3.1, k = 0)
-- statement:
--   Let $F$ be an infinite field, $d\ge 2$, let $\sigma$ be a $d$-cycle of $\{0,\dots,d-1\}$ and let `cuts` be a set of at least two positions. Define the cut shift $J$ by
--   $$
--   J_{x,y}=1 \quad\Longleftrightarrow\quad x\notin\mathrm{cuts}\ \text{and}\ \sigma(y)=x,
--   $$
--   so $J$ is the cyclic shift with the edges entering the cut positions deleted. Then $J$ is a parallel sum
--   $$
--   J=N\,(N+C)^{-1}C
--   $$
--   of two nilpotent matrices $N,C$ with $N+C$ invertible.
--
--   In the paper's notation, deleting the cut edges from the $d$-cycle splits it into $j=|\mathrm{cuts}|$ directed paths, and $J$ is the direct sum $J_{n_1}\oplus\cdots\oplus J_{n_j}$ of nilpotent Jordan blocks in the big-cycle ordering. This is the $k=0$ (purely nilpotent, no invertible primary part) case of the complete realization theorem: the target has $j\ge2$ Jordan blocks, so $\operatorname{rank}J=d-j\le d-2$.
--
--   The construction sets $N=nJ+L$ and $C=cJ+K$, where $K$ and $L$ are supported on the cut edges and the closing edge, and $n=1+t$, $c=1+t^{-1}$ for $t\notin\{0,-1\}$ (such a $t$ exists because $F$ is infinite). Every internal edge then carries residue weight $nc/(n+c)=1$, while cut and closing edges carry weight $0$; moreover $N^d=0$ because every walk of length $d$ meets a deleted edge, and $N+C$ has determinant $(-1)^{d-1}(n+c)^{d-j}\ne0$.
--
--   This is one of the two constructions feeding the complete realization theorem over an infinite field, and it works in every characteristic, including two.
--
--   **Formalization Note** `IsNilpotentResidue` and `parallelSum` are the mission's definitions; the statement is basis-free (no Jordan form is assumed), which is why it can be proved without the nilpotent Jordan normal form.
-- source:
--   Y. Golovanov, Parallel sums of nilpotent elements: exact realization and structured eigenvalue splitting, arXiv:2611.33877 (2026), Section 3, proof of Theorem 3.1, the weighted-cycle case k = 0 (equations (7) and the surrounding determinant and edge-weight computation).

import Definitions.hex_71.hex_e2.Def_Golovanov2026ParallelSum_Defs
import Mathlib

theorem Golovanov2026ParallelSum.weighted_cycle_realization {F : Type*} [Field F] [Infinite F]
    (d : ℕ) (hm : 2 ≤ d) (σ : Equiv.Perm (Fin d))
    (hσ : ∀ y c : Fin d, ∃ k : ℕ, 1 ≤ k ∧ k ≤ d ∧ (σ^[k]) y = c)
    (cuts : Finset (Fin d)) (e₀ : Fin d) (he₀ : e₀ ∈ cuts) (hcard : 2 ≤ cuts.card) :
    IsNilpotentResidue (Matrix.of fun x y => if x ∉ cuts ∧ x = σ y then (1 : F) else 0) := by sorry
