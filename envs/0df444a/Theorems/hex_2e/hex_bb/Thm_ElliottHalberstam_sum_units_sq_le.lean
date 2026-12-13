-- Prove2me | Theorems.hex_2e.hex_bb.Thm_ElliottHalberstam_sum_units_sq_le
-- name    : ElliottHalberstam.sum_units_sq_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:52:20.814741+00:00
-- url     : https://prove2.me/theorems/2ebbf8d4-4671-5fe3-bb58-16b93c153f75
-- title:
--   Deviations mod q bounded by primitive character sums
-- statement:
--   Let $q \ge 1$ and $x \in \mathbb R$. Here $\Lambda$ is the von Mangoldt function, $\psi(x) = \sum_{n \le x} \Lambda(n)$, $\psi(x; q, a) = \sum_{n \le x,\ n \equiv a \ (q)} \Lambda(n)$ (`psiMod`), $\psi(x, \chi) = \sum_{n \le x} \chi(n)\Lambda(n)$ (`psiChar`) and $\varphi$ is Euler's totient. Writing $\chi^*$ for the primitive character inducing $\chi$,
--   $$\sum_{(a, q) = 1} \Big(\psi(x; q, a) - \frac{\psi(x)}{\varphi(q)}\Big)^2 \le \frac{2}{\varphi(q)} \sum_{\chi \ne \chi_0} |\psi(x, \chi^*)|^2 + 2\Big(\sum_{0 < n \le x,\ (n, q) > 1} \Lambda(n)\Big)^2.$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ElliottHalberstam/ElliottHalberstam/BarbanDavenportHalberstam.lean#L101-L154

import Mathlib
import Definitions.hex_f9.hex_ec.Def_BDH_BarbanDavenportHalberstam

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.sum_units_sq_le {q : ℕ} [NeZero q] (x : ℝ) :
    ∑ a ∈ range q with Nat.Coprime a q,
        (psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)) ^ 2 ≤
      2 * ((q.totient : ℝ))⁻¹ *
          ∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ q)),
            ‖psiChar x χ.primitiveCharacter‖ ^ 2 +
        2 * (∑ n ∈ Ioc (0 : ℕ) ⌊x⌋₊ with ¬ Nat.Coprime n q, Λ n) ^ 2 := by sorry
