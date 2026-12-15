-- Prove2me | Theorems.hex_36.hex_b0.Thm_Helfgott_etaTwo_gx_first_case_book_gamma
-- name    : Helfgott.etaTwo_gx_first_case_book_gamma
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-10T01:31:22.139126+00:00
-- url     : https://prove2.me/theorems/36b02161-69c7-5bea-b3a4-f149abd99bd5
-- statement:
--   Corrected version of ``Helfgott.etaTwo_gx_first_case_book`` using the true Euler--Mascheroni constant.
--
--   This is Theorem 3.1.1 (first case) of Helfgott's ternary-Goldbach proof: for $z \ge 2.16\times 10^{20}$, if $\alpha$ has a rational approximation $a/q$ with $q \le z^{1/3}/6$ and $|\delta/z|$ small, then
--
--   $$\|S_{\eta_2}(\alpha,z)\| \le g_x(z)\, r_\alpha\, z,\qquad r_\alpha=\max(1,|\delta|/8)\,q,$$
--
--   where $g_x$ is the minor-arc assembly bound. The published version built $g_x$ from ``Frbook`` with a 34-digit downward truncation of $\gamma$; this node uses the corrected ``Helfgott_MinorTotalNumericsGamma`` package where $g_x$ is built from $e^{\gamma}\log\log r + 2.50637/\log\log r$ exactly as in calr3/ternary-goldbach.

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_4d.hex_57.Def_Helfgott_MinorTotalNumericsGamma
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem etaTwo_gx_first_case_book_gamma (z δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hz : 2.16e20 ≤ z)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ 3 / 4 * z ^ (2 / 3 : ℝ))
    (hδ : |δ / z| ≤ 1 / ((q : ℝ) * (3 / 4 * z ^ (2 / 3 : ℝ))))
    (hqT : (q : ℝ) ≤ z ^ (1 / 3 : ℝ) / 6)
    (hr : 670 ≤ max 1 (|δ| / 8) * (q : ℝ)) :
    ‖coordinatedExpSum etaTwo z α‖ ≤ gxbook z (max 1 (|δ| / 8) * (q : ℝ)) * z := by sorry

end Helfgott
