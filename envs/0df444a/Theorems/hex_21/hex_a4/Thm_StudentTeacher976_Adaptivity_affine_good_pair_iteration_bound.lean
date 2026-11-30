-- Prove2me | Theorems.hex_21.hex_a4.Thm_StudentTeacher976_Adaptivity_affine_good_pair_iteration_bound
-- name    : StudentTeacher976.Adaptivity.affine_good_pair_iteration_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:03:12.596812+00:00
-- url     : https://prove2.me/theorems/21a4762b-a2b7-5e18-972b-e695ffadc6e2
-- title:
--   Quantitative iteration of the good-pair affine recurrence
-- statement:
--   Let $n$ be a nonnegative integer, let $k\ge1$, and let $(N_t)_{t\ge0}$ be a sequence of nonnegative integers. Suppose
--
--   $$
--   N_0\le2^n,\qquad
--   kN_{t+1}\le(k-1)N_t+(k-1)\quad(t\ge0).
--   $$
--
--   Then
--
--   $$
--   N_{k(n+1)}<k.
--   $$
--
--   This is a quantitative iteration bound for the exact affine recurrence in the advice-cover construction in §3.1, pp.20–21. It centers the recurrence at its fixed point $k-1$, giving a residual smaller than the tuple width after an explicit polynomial number of steps. This improves the source's displayed linear accumulation of the additive error, while preserving its recurrence and good-neighbours-only removal rule. Both $k=1$ and $n=0$ are included.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC 2027 submission #976 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, §3.1 pp.20–21, recurrence N_(t+1) ≤ λ N_t + λ and the subsequent advice-size calculation. Derived quantitative refinement by centering this exact recurrence at k−1.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
set_option autoImplicit false

theorem StudentTeacher976.Adaptivity.affine_good_pair_iteration_bound (n k : ℕ) (hk : 0 < k) (N : ℕ → ℕ)
    (hN : N 0 ≤ 2 ^ n)
    (hstep : ∀ t, k * N (t + 1) ≤ (k - 1) * N t + (k - 1)) :
    N (k * (n + 1)) < k := by sorry
