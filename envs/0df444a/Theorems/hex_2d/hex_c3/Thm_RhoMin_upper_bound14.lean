-- Prove2me | Theorems.hex_2d.hex_c3.Thm_RhoMin_upper_bound14
-- name    : RhoMin.upper_bound14
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-11-28T10:47:12.896291+00:00
-- url     : https://prove2.me/theorems/2dc3938e-e47d-4a1c-abf5-b39481180f7a
-- title:
--   Upper bound: some $\sigma \in S_n$ has $2^{\rho(\sigma)} \le n^{14}$
-- statement:
--   Let $\sigma$ be a permutation of $[n] = \{0, 1, \dots, n-1\}$. The graph $H_\sigma$ on $[n]$ has **P-edges** $\{i, i+1\}$ and **V-edges** $\{u, v\}$ with $\sigma(u), \sigma(v)$ consecutive integers. A **PC path** is a sequence of distinct vertices whose consecutive vertices are joined by edges of alternating colours, and $\rho(\sigma)$ is the largest number of vertices of a PC path of $H_\sigma$.
--
--   For every $n \ge 2$ there is a permutation $\sigma$ of $[n]$ with
--
--   $$
--   2^{\rho(\sigma)} \le n^{14} .
--   $$
--
--   Equivalently $\rho_{\min}(n) \le 14 \log_2 n$, the upper half of the main theorem in a form without logarithms.
-- source:
--   "The longest properly coloured path in the union of two Hamiltonian paths has logarithmic order", draft paper, 2026 (unpublished; no public link yet), p. 2, Theorem 1.2(b), second statement

import Definitions.hex_a7.hex_e6.Def_RhoMin_Defs
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Inv
open RhoMin

theorem RhoMin.upper_bound14 {n : ℕ} (hn : 2 ≤ n) : ∃ σ : Equiv.Perm (Fin n), 2 ^ rho σ ≤ n ^ 14 := by sorry
