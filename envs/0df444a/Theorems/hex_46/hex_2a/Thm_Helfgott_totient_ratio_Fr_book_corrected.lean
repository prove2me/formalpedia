-- Prove2me | Theorems.hex_46.hex_2a.Thm_Helfgott_totient_ratio_Fr_book_corrected
-- name    : Helfgott.totient_ratio_Fr_book_corrected
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T02:14:43.256997+00:00
-- url     : https://prove2.me/theorems/462a8702-20b6-5b01-9e9a-0beda1ad246c
-- title:
--   Corrected totient ratio bound against F_book (bounded range)
-- statement:
--   For integers $q \ge 1$ and reals $r$ with
--   $$670 \le r \le 10^{127}, \qquad q \le r,$$
--   the totient ratio satisfies
--   $$\frac{q}{\varphi(q)} \;\le\; F_{\mathrm{book}}(r),$$
--   where $F_{\mathrm{book}}(r) = e^{\gamma_0}\log\log r + \dfrac{2.50637}{\log\log r}$ and
--   $\gamma_0 = 0.5772156649015328606065120900824024$ is the downward truncation of the
--   Euler--Mascheroni constant at 34 decimal places.
--
--   This is the corrected form of `Helfgott.totient_ratio_Fr_book`, which omits any bound on $r$.
--   The unbounded statement is **false**. Mertens' product theorem gives
--   $\frac{q}{\varphi(q)} \sim e^{\gamma} \log\log q$ along primorials, whereas the right-hand side
--   grows only like $e^{\gamma_0}\log\log r$, and
--   $$e^{\gamma} - e^{\gamma_0} = 5.5288\times 10^{-35} > 0.$$
--   Once $\log\log r$ exceeds $2.13\times 10^{17}$ the true value overtakes the bound, so no proof of
--   the unbounded statement can exist. Restricting to $r \le 10^{127}$ keeps
--   $\log\log r \le \log(292.43) < 5.68$, far below the crossing point and inside the range covered
--   by the platform finite-verification certificate, whose leading coefficient
--   $178107237/10^8 = 1.78107237$ lies strictly below $e^{\gamma_0} = 1.781072418$.
--
--   **Formalization note.** Same statement as `Helfgott.div_totient_Fr_precision_book_corrected`
--   after unfolding the definition of `Frbook` from `Definitions.Def_Helfgott_MinorTotalNumerics`.
-- source:
--   Corrected version of platform node Helfgott.totient_ratio_Fr_book (1cfbab40-e4a8-5fb9-810c-3184bd24c0ac). Unbounded form is false; this adds r <= 10^127. Content follows Rosser-Schoenfeld (1962) Theorem 15 as used by calr3/ternary-goldbach Helfgott Lemma C.2.2.

import Mathlib
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem totient_ratio_Fr_book_corrected (q : ℕ) (r : ℝ) (hq : 1 ≤ q) (hr : 670 ≤ r)
    (hrT : r ≤ 10 ^ 127) (hqr : (q : ℝ) ≤ r) :
    (q : ℝ) / Nat.totient q ≤ Frbook r := by sorry

end Helfgott
