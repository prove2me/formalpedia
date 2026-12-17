-- Prove2me | Theorems.hex_44.hex_dc.Thm_QuasiKernelBounds_largeBoundOfOverlap
-- name    : QuasiKernelBounds.largeBoundOfOverlap
-- status  : Proved
-- author  : @username
-- created : 2026-12-17T13:11:39.353824+00:00
-- url     : https://prove2.me/theorems/44dcbb29-d0ce-5320-8e29-fc4407549777
-- title:
--   Large quasi-kernels under bounded overlap of eligible successors ($6/7$)
-- statement:
--   Let $D$ be a finite loopless digraph. Opposite arcs are allowed. Write $N_D^+[Q]$ for the union of $Q$ and its out-neighbors. A quasi-kernel is an independent set $Q$ from which every vertex is reachable in at most two directed steps. Let $E(D)$ be the union of all quasi-kernels of $D$. Its vertices are called eligible.
--
--   For a nonnegative integer $L$, the bounded overlap condition is
--   $$
--   |N_D^+(u)\cap N_D^+(v)\cap E(D)|\le L
--   $$
--   whenever $u$ and $v$ are distinct members of a single quasi-kernel. Here $N_D^+(u)$ is the open out-neighborhood. Each common successor can witness eligibility in a different quasi-kernel.
--
--   There is an absolute constant $c>0$ such that every $n$-vertex digraph satisfying this condition has a quasi-kernel $Q$ with
--   $$
--   |N_D^+[Q]|\ \ge\ c\,\frac{n^{6/7}}{(1+L)^{1/7}}.
--   $$
--
--   For bounded $L$ this gives direct coverage of $\Omega(n^{6/7})$ vertices. The conclusion counts all vertices in the closed out-neighborhood, including those outside $E(D)$. Sources are allowed.
--
--   **Formalization Note** The equivalent integer form is $n^6\le C(1+L)|N_D^+[Q]|^7$ for a positive integer $C$ independent of $n,L,D$.
-- source:
--   Adaptive deletion and common successors inside a quasi-kernel (17 December 2026), §4, p. 4, direct coverage bound for j = 2. Mission https://prove2.me/missions/On_the_small_quasi-kernel_conjecture_and_the_large_quasi-kernel_conjecture

import Definitions.hex_20.hex_a2.Def_QuasiKernelOverlap

set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission

theorem largeBoundOfOverlap :
    ∃ C : ℕ, 0 < C ∧ ∀ (n L : ℕ) (D : Digraph (Fin n)),
      OverlapAtMost D L →
      ∃ Q : Finset (Fin n), OutwardQuasiKernel D Q ∧
        n ^ 6 ≤ C * (L + 1) * (closedOut D Q).card ^ 7 := by sorry

end QuasiKernelBounds
