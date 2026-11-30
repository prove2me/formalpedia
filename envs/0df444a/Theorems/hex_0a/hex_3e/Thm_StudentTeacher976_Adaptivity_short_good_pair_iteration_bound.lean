-- Prove2me | Theorems.hex_0a.hex_3e.Thm_StudentTeacher976_Adaptivity_short_good_pair_iteration_bound
-- name    : StudentTeacher976.Adaptivity.short_good_pair_iteration_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:01:30.781964+00:00
-- url     : https://prove2.me/theorems/0a3e2ad6-e3e7-5105-85d1-0ed5ecea4bdc
-- title:
--   Sharper stopping bound for the good-pair cover recurrence
-- statement:
--   Let $n,k$ be natural numbers with $k\ge1$, and let $(N_t)_{t\ge0}$ be a sequence of natural numbers satisfying
--
--   $$
--   N_0\le2^n,\qquad kN_{t+1}\le(k-1)N_t+(k-1)\quad(t\ge0).
--   $$
--
--   Then
--
--   $$
--   N_{\max\{1,(k-1)n\}}<k.
--   $$
--
--   No monotonicity of the sequence is assumed. The bound includes $n=0$ and $k=1$.
--
--   This is a quantitative refinement for the affine residual recurrence in the source's good-pair covering argument. The quantity $t$ counts offline steps constructing the advice cover; $n$ is the decision-input bit length and $k$ is the tuple width. The new stopping time is at most the previously formalized bound $k(n+1)$ and gives a smaller explicit bound on the number of cover sets.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, §3.1 pp20–21: affine residual recurrence and Algorithm1 advice cover. Derived quantitative refinement of the same recurrence, strengthening the prior formalized k(n+1) iteration bound; this shorter bound is not stated verbatim in the paper.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
set_option autoImplicit false

theorem StudentTeacher976.Adaptivity.short_good_pair_iteration_bound (n k : ℕ) (hk : 0 < k) (N : ℕ → ℕ)
    (hN : N 0 ≤ 2 ^ n)
    (hstep : ∀ t,k * N (t+1) ≤ (k-1) * N t + (k-1)) :
    N (max 1 ((k-1)*n)) < k := by sorry
