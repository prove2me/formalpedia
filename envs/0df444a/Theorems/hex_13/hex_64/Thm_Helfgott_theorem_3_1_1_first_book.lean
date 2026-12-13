-- Prove2me | Theorems.hex_13.hex_64.Thm_Helfgott_theorem_3_1_1_first_book
-- name    : Helfgott.theorem_3_1_1_first_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-11T09:48:48.111754+00:00
-- url     : https://prove2.me/theorems/1364753d-bb73-5baa-aadf-b7156336f44e
-- title:
--   [H, Theorem 3.1.1] first case, first-choice bound with the book functional $C_{x,t}$
-- statement:
--   For $x\ge 2.16\cdot10^{20}$, $2\alpha\equiv a/q+\delta/x \pmod 1$ with $(a,q)=1$, $q\le\tfrac34x^{2/3}$, $|\delta|/x\le 1/(q\,\tfrac34x^{2/3})$ and $q\le x^{1/3}/6$, writing $\delta_0=\max(2,|\delta|/4)$ and $t=\delta_0q$,
--   $$\|S_{\eta_2}(\alpha,x)\|\ \le\ \frac{(0.27125\,C_{x,t}+0.41415)\log t+0.8764}{\sqrt{\delta_0\,\varphi(q)}}\,x+\frac{2.511\,x}{\sqrt t}+\frac{2x}{t}\Bigl(\tfrac{q}{\varphi(q)}\bigl(\tfrac{13}4\log t+7.82\bigr)+13.66\log t+37.55\Bigr)+3.8\,x^{5/6}.$$
--   This is [H, Theorem 3.1.1] for the first case, in the normalisation of the book functional $C_{x,t}$; the platform constant `Rbook` is exactly $0.27125\,C_{x,t}+0.41415$.
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/MinorArcs/FirstChoiceFinal.lean, theorem_3_1_1_first (with x in place of T=x^{1/3})

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Definitions.hex_eb.hex_fd.Def_TGRZ_Cxtbook
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem theorem_3_1_1_first_book (x δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hx : 2.16e20 ≤ x)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / x : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ 3 / 4 * x ^ (2 / 3 : ℝ))
    (hδ : |δ / x| ≤ 1 / ((q : ℝ) * (3 / 4 * x ^ (2 / 3 : ℝ))))
    (hqT : (q : ℝ) ≤ x ^ (1 / 3 : ℝ) / 6) :
    ‖coordinatedExpSum etaTwo x α‖ ≤
      ((0.27125 * Cxtbook (x ^ (1 / 3 : ℝ)) (max 2 (|δ| / 4) * (q : ℝ)) + 0.41415) *
          Real.log (max 2 (|δ| / 4) * (q : ℝ)) + 0.8764) /
          √(max 2 (|δ| / 4) * (Nat.totient q : ℝ)) * x +
        2.511 * x / √(max 2 (|δ| / 4) * (q : ℝ)) +
        2 * x / (max 2 (|δ| / 4) * (q : ℝ)) *
          ((q : ℝ) / (Nat.totient q : ℝ) * (13 / 4 * Real.log (max 2 (|δ| / 4) * (q : ℝ)) + 7.82) +
            13.66 * Real.log (max 2 (|δ| / 4) * (q : ℝ)) + 37.55) +
        3.8 * x ^ (5 / 6 : ℝ) := by sorry

end Helfgott
