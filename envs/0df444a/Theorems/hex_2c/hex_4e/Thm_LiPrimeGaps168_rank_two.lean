-- Prove2me | Theorems.hex_2c.hex_4e.Thm_LiPrimeGaps168_rank_two
-- name    : LiPrimeGaps168.rank_two
-- status  : Open
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T14:02:16.214647+00:00
-- url     : https://prove2.me/theorems/2c4e9eca-7982-5eae-a1a3-3bfba3d0cf9f
-- title:
--   Weil bound for the zero-extended rank-two trace
-- statement:
--   For a prime $p$, put $e_p(x)=\exp(2\pi i x/p)$ for integer representatives. Set $U_p(0)=0$ and, for $z\ne0$, let
--   $$U_p(z)=p^{-1/2}\sum_{u\in\mathbb F_p^\times}e_p(u+z/u).$$
--   Show that $|U_p(z)|\le 2$ for every prime $p$ and every $z\in\mathbb F_p$.
-- source:
--   Xinrui Li, Prime gaps of at most 168 from a 37-dimensional sieve, https://github.com/Clrs17/PrimeGaps168/blob/8266961432afddb5f3d1d590947f21d868b82616/paper/main.pdf, Appendix A, Input A.2, p. 46

import Mathlib

namespace LiPrimeGaps168
theorem rank_two (p : ℕ) [Fact p.Prime] (z : ZMod p) :
    ‖(if z = 0 then (0 : ℂ) else
       (∑ u : (ZMod p)ˣ, ZMod.stdAddChar ((u : ZMod p) + z / (u : ZMod p))) /
       (Real.sqrt p : ℂ))‖ ≤ 2 := by sorry
end LiPrimeGaps168
