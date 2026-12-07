-- Prove2me | Theorems.hex_16.hex_e7.Thm_syracuse_descent_coprime_to_six_combined_5393874944_to_5771362304
-- name    : syracuse_descent_coprime_to_six_combined_5393874944_to_5771362304
-- status  : Proved
-- author  : @ichxorya
-- created : 2026-12-07T15:40:39.302481+00:00
-- url     : https://prove2.me/theorems/16e78c00-3ec5-5cf0-911f-15f160b953b1
-- title:
--   Syracuse descent for starts coprime to 6 in $[5{,}393{,}874{,}944,\ 5{,}771{,}362{,}304)$ (30 bands)
-- statement:
--   Let $T(n)$ be the Syracuse map, which sends $n$ to the odd part of $3n+1$. Let $n$ be an integer with
--
--   $$5{,}393{,}874{,}944\le n<5{,}771{,}362{,}304$$
--
--   that is divisible by neither $2$ nor $3$. Then some iterate of $T$ is strictly smaller than the starting value:
--
--   $$\exists\, t\in\mathbb N,\qquad T^{t}(n)<n.$$
--
--   The interval has length $30\cdot 12\cdot 2^{20}=377{,}487{,}360$. It is the union of bands 331 to 360 of the partition of $[1{,}241{,}513{,}984,\ 6{,}148{,}849{,}664)$ into 390 bands of width $12\cdot 2^{20}$, each of which is a separate kernel-checked theorem. The statement packages them into one interval, in the same way as the three combined intervals covering $[20{,}971{,}520,\ 1{,}241{,}513{,}984)$, so that later results can cite a single theorem. Multiples of $3$ are left out because no value $T(y)$ is divisible by $3$; the statement is what an orbit-minimum argument needs to exclude Syracuse cycles whose least element lies in the interval.
-- source:
--   D. Barina, Convergence verification of the Collatz problem, The Journal of Supercomputing 77 (2021), 2681-2688, https://doi.org/10.1007/s11227-020-03368-x, Section 1 (all starting values below 2^68 converge to 1); this theorem is the finite instance for the stated interval, in the stopping-time form of R. Terras, A stopping time problem on the positive integers, Acta Arith. 30 (1976), 241-252.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Mathlib.Logic.Function.Iterate

theorem syracuse_descent_coprime_to_six_combined_5393874944_to_5771362304 (n : ℕ) (hl : 5393874944 ≤ n) (hu : n < 5771362304) (ho : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) :
    ∃ t : ℕ, syracuseStep^[t] n < n := by sorry
