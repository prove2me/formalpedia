-- Prove2me | Theorems.hex_3d.hex_49.Thm_Helfgott_etaTwo_second_case_bridge_core_book
-- name    : Helfgott.etaTwo_second_case_bridge_core_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T04:17:31.851756+00:00
-- url     : https://prove2.me/theorems/3d4959a2-d2dd-5574-9eaf-5b66e084b4b0
-- title:
--   [H,§6.3.2] case (c) assembled: $|S_{\eta_2}|\le1.434\,T^{5/2}(\log T)^{3/2}$ given $q'/\varphi(q')\le1.948\log\log T+1$
-- statement:
--   ## [H, §6.3.2] case (c), assembled: bridge once $q'/\varphi(q')$ is controlled
--
--   Let $z\ge2.16\cdot10^{20}$, $T=z^{1/3}$, and suppose $2\alpha\equiv a'/q'+\delta'/z\pmod1$, $(a',q')=1$, $q'\le\tfrac34z^{2/3}$, $|\delta'|/z\le1/(q'\cdot\tfrac34z^{2/3})$, $q'\le T/6$, the coexistence bound $2\tfrac{T}{6}(1-\tfrac{T/6}{\tfrac34T^2})\le|\delta'|q'/4$, **and** the Mertens-type input $q'/\varphi(q')\le1.948\log\log T+1$. Then
--   $$\|S_{\eta_2}(\alpha,z)\|\ \le\ 1.434\ T^{5/2}(\log T)^{3/2}.$$
--
--   **Proof content.** This is `bridge_le` (`MinorArcs/SecondBridge.lean`) with the single analytic input advertised: apply the *first* case of [H, Theorem 3.1.1] at $\delta_0q'$ (sibling node `etaTwo_first_case_core_book_v2`), then dominate each of its four terms using $t=\delta_0q'\ge T/3.0001$, $\delta_0\varphi(q')=t/(q'/\varphi(q'))\ge T/(3.0001(1.948\log L+1))$, $C_{T,t}\le\log\log T-1.06$, and elementary Taylor bounds for $\log T,\sqrt T,\sqrt L$ at $T\ge6\cdot10^6$. The ratio bound itself is the separate child node `etaTwo_second_case_bridge_ratio_book`.
--
--   Source: `calr3/ternary-goldbach`, `TernaryGoldbach/MinorArcs/SecondBridge.lean` (`bridge_le`, `Cxt_le_loglog`, `bridge_numeric_main`, `bridge_numeric_third`).
-- source:
--   calr3/ternary-goldbach MinorArcs/SecondBridge.lean bridge_le (assembly part)

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem etaTwo_second_case_bridge_core_book (z δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hz : 2.16e20 ≤ z)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ 3 / 4 * z ^ (2 / 3 : ℝ))
    (hδ : |δ / z| ≤ 1 / ((q : ℝ) * (3 / 4 * z ^ (2 / 3 : ℝ))))
    (hqT : (q : ℝ) ≤ z ^ (1 / 3 : ℝ) / 6)
    (hratio : (q : ℝ) / (Nat.totient q : ℝ) ≤ 1.948 * Real.log (Real.log (z ^ (1 / 3 : ℝ))) + 1)
    (hlow : 2 * (z ^ (1 / 3 : ℝ) / 6) *
        (1 - (z ^ (1 / 3 : ℝ) / 6) / (3 / 4 * z ^ (2 / 3 : ℝ))) ≤ |δ| * (q : ℝ) / 4) :
    ‖coordinatedExpSum etaTwo z α‖ ≤
      1.434 * ((z ^ (1 / 3 : ℝ)) ^ 2 * √(z ^ (1 / 3 : ℝ))) *
        (Real.log (z ^ (1 / 3 : ℝ)) * √(Real.log (z ^ (1 / 3 : ℝ)))) := by sorry

end Helfgott
