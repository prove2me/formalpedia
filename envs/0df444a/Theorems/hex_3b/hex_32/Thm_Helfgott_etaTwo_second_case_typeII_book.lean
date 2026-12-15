-- Prove2me | Theorems.hex_3b.hex_32.Thm_Helfgott_etaTwo_second_case_typeII_book
-- name    : Helfgott.etaTwo_second_case_typeII_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T04:50:31.283217+00:00
-- url     : https://prove2.me/theorems/3b32ee1b-f6a7-5962-b7fa-48141a9c2134
-- title:
--   [H,§6.3.2] second choice, Type II block: $|S_{II}|\le1.413\,L\sqrt L\,T^2\sqrt T$
-- statement:
--   ## [H, §4.2] second-choice Type II: cases (a),(b) of §6.3.2, Type II block
--
--   Same hypotheses as the Type I sibling ($z\ge2.16\cdot10^{20}$, $T=z^{1/3}$, $2\alpha\equiv a/q+\delta/z$, second-choice quality $Q_0=T^2/349$), now in cases (a)/(b): either $q>T/6$, or $q\le T/6$ with $|\delta|>8$ and $8\,T/6<|\delta|q$. Then, with $U=\lfloor1225T\rfloor$, $V=\lfloor T/3\rfloor$,
--   $$\|S_{II}(\alpha;z,U,V)\|\ \le\ 1.413\,(L\sqrt L)\,(T^2\sqrt T).$$
--
--   **Proof content.** `typeII_second` (`MinorArcs/SecondTypeIIa.lean`, 730 lines, and `SecondTypeIIb.lean`, 792 lines) — [H, (6.38), (6.39), (6.41)]: the two sub-cases (a) $q>T/6$ and (b) $8T/6<|\delta|q$ are the "Type II large / small" splits, each reduced to the bilinear (Lemma 4.1.1-type) estimate with $U\asymp1225T$, $V\asymp T/3$, plus the $\eta_2$ smoothing facts.
--
--   Source: `calr3/ternary-goldbach`, `TernaryGoldbach/MinorArcs/SecondTypeIIa.lean`, `SecondTypeIIb.lean`; [H, (6.38), (6.39), (6.41)].
-- source:
--   calr3/ternary-goldbach SecondTypeIIa.lean + SecondTypeIIb.lean (typeII_second)

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
import Definitions.hex_d1.hex_ab.Def_Helfgott_MinorArcTypeSums
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem etaTwo_second_case_typeII_book (z δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hz : 2.16e20 ≤ z)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ z ^ (2 / 3 : ℝ) / 349)
    (hδ : |δ / z| ≤ 1 / ((q : ℝ) * (z ^ (2 / 3 : ℝ) / 349)))
    (hcase : (z ^ (1 / 3 : ℝ) / 6 < (q : ℝ)) ∨
      ((q : ℝ) ≤ z ^ (1 / 3 : ℝ) / 6 ∧ 8 < |δ| ∧ 8 * (z ^ (1 / 3 : ℝ) / 6) < |δ| * (q : ℝ))) :
    ‖typeII α z (Nat.floor (1225 * z ^ (1 / 3 : ℝ))) (Nat.floor (z ^ (1 / 3 : ℝ) / 3))‖ ≤
      1.413 * (Real.log (z ^ (1 / 3 : ℝ)) * √(Real.log (z ^ (1 / 3 : ℝ)))) *
        ((z ^ (1 / 3 : ℝ)) ^ 2 * √(z ^ (1 / 3 : ℝ))) := by sorry

end Helfgott
