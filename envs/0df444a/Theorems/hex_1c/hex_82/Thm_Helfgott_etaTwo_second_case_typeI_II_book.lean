-- Prove2me | Theorems.hex_1c.hex_82.Thm_Helfgott_etaTwo_second_case_typeI_II_book
-- name    : Helfgott.etaTwo_second_case_typeI_II_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T03:46:03.926648+00:00
-- url     : https://prove2.me/theorems/1c8233fd-c1fd-542a-aeb9-6e32a90f7daf
-- title:
--   [H,§6.3.2] cases (a),(b): $|S_{\eta_2}|\le(0.0717L^2+3199.9L+8471)T^2+1.413L\sqrt L\,T^2\sqrt T+9L$
-- statement:
--   ## [H, §6.3.2], cases (a) and (b): Type I + Type II blocks of the second choice
--
--   Let $z\ge 2.16\cdot10^{20}$, $T=z^{1/3}$, and suppose $2\alpha\equiv a'/q'+\delta'/z\pmod1$ with $(a',q')=1$ and the *small* re-approximation quality $Q_0=T^2/349$ (i.e. $q'\le T^2/349$ and $|\delta'|/z\le 1/(q'\,T^2/349)$). Put $L=\log T$.
--
--   If either (a) $q'>T/6$, or (b) $q'\le T/6$, $|\delta'|>8$ and $8\,T/6<|\delta'|q'$, then
--   $$\|S_{\eta_2}(\alpha,z)\|\ \le\ \big(0.0717L^2+3199.9L+8471.0\big)T^2+1.413\,(L\sqrt L)\,(T^2\sqrt T)+9L .$$
--
--   **Proof content.** `norm_S_le_parts` (Vaughan split into `typeILog`, `typeI2`, `typeII`), `typeI_second` (the second-choice Type I estimate, i.e. `SecondTypeI1.lean` + `SecondTypeI2.lean`) and `typeII_second` (the second-choice Type II estimates in cases (a)/(b), i.e. (6.38), (6.39) and (6.41) of `SecondTypeIIa.lean`/`SecondTypeIIb.lean`); the last summand is $3\log z=9L$.
--
--   Source: `calr3/ternary-goldbach`, `TernaryGoldbach/MinorArcs/SecondFinal.lean` (cases (a)/(b) of `theorem_3_1_1_second`), `SecondTypeI1/2.lean`, `SecondTypeIIa/b.lean`.
-- source:
--   calr3/ternary-goldbach SecondFinal.lean theorem_3_1_1_second cases (a)/(b)

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem etaTwo_second_case_typeI_II_book (z δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hz : 2.16e20 ≤ z)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ z ^ (2 / 3 : ℝ) / 349)
    (hδ : |δ / z| ≤ 1 / ((q : ℝ) * (z ^ (2 / 3 : ℝ) / 349)))
    (hcase : (z ^ (1 / 3 : ℝ) / 6 < (q : ℝ)) ∨
      ((q : ℝ) ≤ z ^ (1 / 3 : ℝ) / 6 ∧ 8 < |δ| ∧ 8 * (z ^ (1 / 3 : ℝ) / 6) < |δ| * (q : ℝ))) :
    ‖coordinatedExpSum etaTwo z α‖ ≤
      (0.0717 * Real.log (z ^ (1 / 3 : ℝ)) ^ 2 + 3199.9 * Real.log (z ^ (1 / 3 : ℝ)) + 8471.0) *
          (z ^ (1 / 3 : ℝ)) ^ 2 +
        1.413 * (Real.log (z ^ (1 / 3 : ℝ)) * √(Real.log (z ^ (1 / 3 : ℝ)))) *
          ((z ^ (1 / 3 : ℝ)) ^ 2 * √(z ^ (1 / 3 : ℝ))) +
        3 * (3 * Real.log (z ^ (1 / 3 : ℝ))) := by sorry

end Helfgott
