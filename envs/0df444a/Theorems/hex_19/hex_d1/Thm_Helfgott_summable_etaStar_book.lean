-- Prove2me | Theorems.hex_19.hex_d1.Thm_Helfgott_summable_etaStar_book
-- name    : Helfgott.summable_etaStar_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T22:21:58.169287+00:00
-- url     : https://prove2.me/theorems/19d1c211-2fdd-5d01-b924-af65e2ee6dca
-- title:
--   Summability of the eta-star coefficients
-- statement:
--   For every $x>0$ the series $\sum_{n} \|\Lambda(n)\,\eta_*(n/x)\|$ of the coefficient norms of the eta-star exponential sum converges. Since $\eta_2$ is supported in $[1/4,1]$, the Mellin average $\eta_*(t)=\int_0^\infty \eta_2(49t/w)\,\varphi(w)\,dw/w$ only sees scales $w\asymp t$, and there $\varphi(w)/w = w e^{-w^2/2}$; hence $|\eta_*(t)| \lesssim t^2 e^{-c t^2}$ with Gaussian decay. Together with $\Lambda(n)\le \log n$ this gives convergence.

import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem summable_etaStar_book (x : ℝ) (hx : 0 < x) :
    Summable fun n : ℕ => ‖((ArithmeticFunction.vonMangoldt n * etaStar (n / x) : ℝ) : ℂ)‖ := by sorry

end Helfgott
