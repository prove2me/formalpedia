-- Prove2me | Theorems.hex_18.hex_cf.Thm_QuasiKernelBounds_smallBoundOfOverlap
-- name    : QuasiKernelBounds.smallBoundOfOverlap
-- status  : Proved
-- author  : @username
-- created : 2026-12-17T13:11:56.720587+00:00
-- url     : https://prove2.me/theorems/18cf2a2a-d996-57ec-a9df-d91c6607b564
-- title:
--   Small quasi-kernels under bounded overlap of eligible successors ($7/8$)
-- statement:
--   Let $D$ be a finite loopless digraph. Opposite arcs are allowed. Write $N_D^+[Q]$ for the union of $Q$ and its out-neighbors. A quasi-kernel is an independent set $Q$ from which every vertex is reachable in at most two directed steps. Let $E(D)$ be the union of all quasi-kernels of $D$. Its vertices are called eligible.
--
--   For a nonnegative integer $L$, the bounded overlap condition is
--   $$
--   |N_D^+(u)\cap N_D^+(v)\cap E(D)|\le L
--   $$
--   whenever $u$ and $v$ are distinct members of a single quasi-kernel. Here $N_D^+(u)$ is the open out-neighborhood. Each common successor can witness eligibility in a different quasi-kernel.
--
--   There is an absolute constant $c>0$ such that every **source-free** $n$-vertex digraph satisfying this condition has a quasi-kernel $Q$ with
--   $$
--   n-|Q|\ \ge\ c\,\frac{n^{7/8}}{(1+L)^{1/8}}.
--   $$
--
--   For bounded $L$ this gives a quasi-kernel of size at most $n-\Omega(n^{7/8})$. The witness may differ from the one maximizing direct coverage.
--
--   **Formalization Note** The equivalent integer form is $n^7\le C(1+L)(n-|Q|)^8$ for a positive integer $C$ independent of $n,L,D$.
-- source:
--   Adaptive deletion and common successors inside a quasi-kernel (17 December 2026), §4, p. 4, source-free omission bound for j = 2. Mission https://prove2.me/missions/On_the_small_quasi-kernel_conjecture_and_the_large_quasi-kernel_conjecture

import Definitions.hex_20.hex_a2.Def_QuasiKernelOverlap

set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission

theorem smallBoundOfOverlap :
    ∃ C : ℕ, 0 < C ∧ ∀ (n L : ℕ) (D : Digraph (Fin n)),
      OverlapAtMost D L → SourceFree D →
      ∃ Q : Finset (Fin n), OutwardQuasiKernel D Q ∧
        n ^ 7 ≤ C * (L + 1) * (n - Q.card) ^ 8 := by sorry

end QuasiKernelBounds
