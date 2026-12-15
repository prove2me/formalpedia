-- Prove2me | Theorems.hex_0c.hex_04.Thm_Erdos4Analytic_maynard_limsup
-- name    : Erdos4Analytic.maynard_limsup
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T21:31:27.887619+00:00
-- url     : https://prove2.me/theorems/0c041472-c3ec-5b7c-8374-097e540ce831
-- title:
--   Maynard: unbounded normalized gaps between consecutive primes
-- statement:
--   For
--
--   $$
--   S(x)=\frac{(\log x)(\log\log x)(\log\log\log\log x)}{(\log\log\log x)^2},
--   $$
--
--   Maynard's Theorem 1 states that
--
--   $$
--   \limsup_{n\to\infty}\frac{p_{n+1}-p_n}{S(p_n)}=+\infty.
--   $$
--
--   Here $p_n$ is the $n$-th prime and the logarithms are real logarithms. The formal statement expresses this as an `EReal` limsup along `Filter.atTop`. The natural-number gap is explicitly related to the real difference of consecutive primes in the reduction.
-- source:
--   James Maynard, Large gaps between primes, https://arxiv.org/pdf/1408.5110v2, p. 1, Theorem 1

import Definitions.hex_d6.hex_7b.Def_Erdos4Core

open Filter Asymptotics Topology Real

namespace Erdos4Analytic

theorem maynard_limsup :
    limsup (fun n : ℕ => (Erdos4.normalizedMaynardGap n : EReal)) atTop = ⊤ := by
  sorry

end Erdos4Analytic
