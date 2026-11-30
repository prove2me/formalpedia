-- Prove2me | Theorems.hex_2c.hex_70.Thm_MathlibGap_LSeries_sigma_zero_sq
-- name    : MathlibGap.LSeries_sigma_zero_sq
-- status  : Proved
-- author  : @domodus
-- created : 2026-11-27T16:45:56.497995+00:00
-- url     : https://prove2.me/theorems/2c70b347-1a95-48d8-8f9a-52e078fa1076
-- title:
--   $\sum_{n\ge1} d(n)^2 n^{-s}=\zeta(s)^4/\zeta(2s)$ for $\operatorname{Re}s>1$
-- statement:
--   Let $d(n)$ be the number of divisors of $n$. For every complex $s$ with $\operatorname{Re}s>1$,
--
--   $$\sum_{n=1}^{\infty}\frac{d(n)^2}{n^s}=\frac{\zeta(s)^4}{\zeta(2s)}.$$
--
--   This is Ramanujan's identity. Both sides have Euler products, and at a prime $p$ with $x=p^{-s}$ the local factors agree because $\sum_{e\ge0}(e+1)^2x^e=(1-x^2)/(1-x)^4$. In the formal statement $d(n)$ is `ArithmeticFunction.sigma 0 n` and the left side is Mathlib's `LSeries`. It gives the diagonal term in the fourth moment of $\zeta$ on the critical line.
-- source:
--   S. Ramanujan, Some formulae in the analytic theory of numbers, Messenger of Math. 45 (1916); E. C. Titchmarsh, The Theory of the Riemann Zeta-Function, 2nd ed., eq. (1.2.10).

import Mathlib

namespace MathlibGap

theorem LSeries_sigma_zero_sq {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (((ArithmeticFunction.sigma 0 n) ^ 2 : ℕ) : ℂ)) s =
      riemannZeta s ^ 4 / riemannZeta (2 * s) := by sorry

end MathlibGap
