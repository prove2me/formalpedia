-- Prove2me | Theorems.hex_11.hex_7b.Thm_Helfgott_etaTwo_second_case_bridge_book
-- name    : Helfgott.etaTwo_second_case_bridge_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T03:46:04.128132+00:00
-- url     : https://prove2.me/theorems/117b1b1a-b5c3-580f-9153-09c3c2e89bd7
-- title:
--   [H,§6.3.2] case (c) bridge: $|S_{\eta_2}|\le1.434\,T^{5/2}(\log T)^{3/2}$
-- statement:
--   ## [H, §6.3.2], case (c): the bridge
--
--   Let $z\ge2.16\cdot10^{20}$, $T=z^{1/3}$; suppose $2\alpha\equiv a'/q'+\delta'/z$ with $(a',q')=1$, $q'\le\tfrac34z^{2/3}$, $|\delta'|/z\le1/(q'\cdot\tfrac34z^{2/3})$, $q'\le T/6$, and the *coexistence* lower bound
--   $$2\,\frac{T}{6}\Big(1-\frac{T/6}{\tfrac34T^2}\Big)\ \le\ \rac{|\delta'|\,q'}{4}.$$
--   Then
--   $$\|S_{\eta_2}(\alpha,z)\|\ \le\ 1.434\,T^{5/2}(\log T)^{3/2}.$$
--
--   **Proof content.** `bridge_le` (`MinorArcs/SecondBridge.lean`): the assumptions force $\delta_0'q'\ge 2\cdot\tfrac{T}{6}(1-\tfrac{T/6}{Q})$, so the *first* case of [H, Theorem 3.1.1] applies to $a'/q'$, giving $1.434\,T^{5/2}(\log T)^{3/2}$ for free; this is the case [H] overlooks (see `NOTES.md`).
--
--   Source: `calr3/ternary-goldbach`, `TernaryGoldbach/MinorArcs/SecondBridge.lean`, theorem `bridge_le`.
-- source:
--   calr3/ternary-goldbach MinorArcs/SecondBridge.lean bridge_le

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem etaTwo_second_case_bridge_book (z δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hz : 2.16e20 ≤ z)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ 3 / 4 * z ^ (2 / 3 : ℝ))
    (hδ : |δ / z| ≤ 1 / ((q : ℝ) * (3 / 4 * z ^ (2 / 3 : ℝ))))
    (hqT : (q : ℝ) ≤ z ^ (1 / 3 : ℝ) / 6)
    (hlow : 2 * (z ^ (1 / 3 : ℝ) / 6) * (1 - (z ^ (1 / 3 : ℝ) / 6) / (3 / 4 * z ^ (2 / 3 : ℝ))) ≤
      |δ| * (q : ℝ) / 4) :
    ‖coordinatedExpSum etaTwo z α‖ ≤
      1.434 * ((z ^ (1 / 3 : ℝ)) ^ 2 * √(z ^ (1 / 3 : ℝ))) *
        (Real.log (z ^ (1 / 3 : ℝ)) * √(Real.log (z ^ (1 / 3 : ℝ)))) := by sorry

end Helfgott
