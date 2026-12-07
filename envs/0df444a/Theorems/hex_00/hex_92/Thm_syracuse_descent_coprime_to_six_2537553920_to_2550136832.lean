-- Prove2me | Theorems.hex_00.hex_92.Thm_syracuse_descent_coprime_to_six_2537553920_to_2550136832
-- name    : syracuse_descent_coprime_to_six_2537553920_to_2550136832
-- status  : Proved
-- author  : @ichxorya
-- created : 2026-12-07T14:40:30.294483+00:00
-- url     : https://prove2.me/theorems/00923e3d-8c2f-5142-a28a-a6f9f3e89a1b
-- title:
--   Syracuse descent for starts coprime to 6 in $[2{,}537{,}553{,}920,\ 2{,}550{,}136{,}832)$
-- statement:
--   Let $T(n)$ be the Syracuse map, which sends $n$ to the odd part of $3n+1$. Let $x$ be an integer with
--
--   $$2{,}537{,}553{,}920\le x<2{,}550{,}136{,}832$$
--
--   that is divisible by neither $2$ nor $3$. Then some iterate of $T$ is strictly smaller than the starting value:
--
--   $$\exists\, t\in\mathbb N,\qquad T^{t}(x)<x.$$
--
--   The band has width $12\cdot 2^{20}=12{,}582{,}912$ and is band 104 of 390 in a partition of $[1{,}241{,}513{,}984,\ 6{,}148{,}849{,}664)$, continuing the 97 bands of the same width between $20{,}971{,}520$ and $1{,}241{,}513{,}984$. Multiples of $3$ are left out on purpose: a value $T(y)$ is never divisible by $3$, so no multiple of $3$ lies on a cycle of $T$, and the statement is exactly what is needed to show that the least element of a Syracuse cycle cannot lie in this band. This is a finite statement, an instance of the computational verification of the Collatz conjecture for all starting values below $2^{68}$.
-- source:
--   D. Barina, Convergence verification of the Collatz problem, The Journal of Supercomputing 77 (2021), 2681-2688, https://doi.org/10.1007/s11227-020-03368-x, Section 1 (all starting values below 2^68 converge to 1); this theorem is the finite instance for the stated band, in the stopping-time form of R. Terras, A stopping time problem on the positive integers, Acta Arith. 30 (1976), 241-252.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Mathlib.Logic.Function.Iterate

theorem syracuse_descent_coprime_to_six_2537553920_to_2550136832 (x : ℕ) (hl : 2537553920 ≤ x) (hu : x < 2550136832)
    (hodd : ¬2 ∣ x) (hthree : ¬3 ∣ x) : ∃ t : ℕ, syracuseStep^[t] x < x := by sorry
