-- Prove2me | Theorems.hex_1a.hex_99.Thm_RhoMin_every_n
-- name    : RhoMin.every_n
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-11-28T10:46:53.187052+00:00
-- url     : https://prove2.me/theorems/1a99d530-37af-5cf7-be0c-08e674f1009b
-- title:
--   Upper bound: some $\sigma \in S_n$ has $\rho(\sigma) \le 14\lfloor \log_2 n \rfloor - 19$
-- statement:
--   Let $\sigma$ be a permutation of $[n] = \{0, 1, \dots, n-1\}$. The graph $H_\sigma$ on $[n]$ has **P-edges** $\{i, i+1\}$ and **V-edges** $\{u, v\}$ with $\sigma(u), \sigma(v)$ consecutive integers. A **PC path** is a sequence of distinct vertices whose consecutive vertices are joined by edges of alternating colours, and $\rho(\sigma)$ is the largest number of vertices of a PC path of $H_\sigma$.
--
--   For every $n \ge 8$ there is a permutation $\sigma$ of $[n]$ with
--
--   $$
--   \rho(\sigma) \le 14 \lfloor \log_2 n \rfloor - 19 .
--   $$
--
--   This is the quantitative form of the upper half of the main theorem.
--
--   **Formalization Note** The inequality is written as $\rho(\sigma) + 19 \le 14 \lfloor \log_2 n \rfloor$, with $\lfloor \log_2 n \rfloor$ the natural number `Nat.log 2 n`, so that no truncated subtraction occurs.
-- source:
--   "The longest properly coloured path in the union of two Hamiltonian paths has logarithmic order", draft paper, 2026 (unpublished; no public link yet), p. 2, Theorem 1.2(b), first statement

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

theorem RhoMin.every_n {n : ℕ} (hn : 8 ≤ n) : ∃ σ : Equiv.Perm (Fin n), rho σ + 19 ≤ 14 * Nat.log 2 n := by sorry
