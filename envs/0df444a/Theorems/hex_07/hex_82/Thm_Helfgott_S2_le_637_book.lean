-- Prove2me | Theorems.hex_07.hex_82.Thm_Helfgott_S2_le_637_book
-- name    : Helfgott.S2_le_637_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T04:14:43.588551+00:00
-- url     : https://prove2.me/theorems/0782f64b-1aef-5afc-aae2-7020a39d5170
-- title:
--   Helfgott.S2_le_637_book
-- statement:
--   Let $\alpha$ be close to a reduced fraction $a/q$ with $|2\alpha-a/q-k|\le 1/(qQ)$, and let $x>0$, $W$ with $2q<W$, $3.5W\le Q$, $W\ge 50000$, and $W/2\le W'\le W$, $U'\ge x/(2W)$. Then $$S_2(\alpha,x,U',W',W)\;\le\;\Big(\frac{x}{4\varphi(q)\log\frac{W}{2q}}+\frac{q}{\varphi(q)}\,\frac{W}{\log\frac{W}{2q}}\Big)\sum_{W'<p\le W}(\log p)^2 .$$ This is estimate (5.54) of Helfgott's book in the special case $c=2q$, $m=1/4$ (the one feeding (6.37)), obtained from the large sieve on blocks of $2q$ consecutive integers; it is the second-moment input for the Type II minor-arc bound.

import Mathlib
import Definitions.hex_63.hex_4c.Def_V2T33_TIIDefs2
import Definitions.hex_5c.hex_81.Def_V2T34_TIIDefs3

open Real MeasureTheory

namespace Helfgott

/-- **[H, (5.54)]** in the form used for (6.37): with `c = 2q`, `m = 1/4`,
`S₂ ≤ (x/(4φ log(W/2q)) + (q/φ) W/log(W/2q)) Σ(log p)²`. -/
theorem S2_le_637_book {α x Q U' W' W : ℝ} {a k : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hcop : IsCoprime a (q : ℤ)) (hα : |2 * α - a / q - k| ≤ 1 / (q * Q)) (hx : 0 < x)
    (hqW : 2 * q < W) (hQW : 3.5 * W ≤ Q) (hW : 50000 ≤ W) (hW'W : W / 2 ≤ W') (hWW : W' ≤ W)
    (hU' : x / (2 * W) ≤ U') :
    TernaryGoldbach.MinorArcs.S2 α x U' W' W ≤
      (x / (4 * Nat.totient q * Real.log (W / (2 * q))) +
      q / Nat.totient q * (W / Real.log (W / (2 * q)))) *
      TernaryGoldbach.MinorArcs.logSqSum W' W := by sorry

end Helfgott
