-- Prove2me | Theorems.hex_29.hex_e3.Thm_Helfgott_lemma_5_2_3_b_book
-- name    : Helfgott.lemma_5_2_3_b_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T04:48:59.983951+00:00
-- url     : https://prove2.me/theorems/29e32734-efc2-53a7-aed7-133ce5469090
-- title:
--   Helfgott.lemma_5_2_3_b_book
-- statement:
--   Let $\alpha$ satisfy $|2\alpha-a/q-k|\le 1/(qQ)$ with $q\ge1$, and let $W$ satisfy $2q<W$, $3.5W\le Q$, $W\ge 50000$, and $W/2\le W'\le W$. Then for all reals $A_0,A_1$ the weighted second moment over the integers $A_0<m\le A_1$ satisfies $$\sum_{A_0<m\le A_1,\ m\text{ odd}}\Big|\sum_{W'<p\le W}(\log p)e(\alpha m p)\Big|^2 \le \Big\lceil\frac{A_1-A_0}{2q}\Big\rceil\cdot\frac{q}{\varphi(q)}\cdot\frac{W}{\log(W/2q)}\cdot\sum_{W'<p\le W}(\log p)^2 .$$ This is Lemma 5.2.3(b) of Helfgott's book: split the block into blocks of $2q$ consecutive integers and apply the large sieve with the weight $1/\varphi(r)$; it is the input that produces the $S_2$ bounds (5.54) and (5.56).

import Mathlib
import Definitions.hex_63.hex_4c.Def_V2T33_TIIDefs2
import Definitions.hex_5c.hex_81.Def_V2T34_TIIDefs3

open Real MeasureTheory

namespace Helfgott

/-- **[H, Lemma 5.2.3(b)]**: on blocks of `2q` consecutive integers, the weighted second moment of
`S(αm)` is at most `⌈(A₁−A₀)/2q⌉·(q/φ)·(W/log(W/2q))·Σ(log p)²`. -/
theorem lemma_5_2_3_b_book {α Q : ℝ} {a k : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hα : |2 * α - a / q - k| ≤ 1 / (q * Q)) {W' W : ℝ} (hqW : 2 * q < W) (hQW : 3.5 * W ≤ Q)
    (hW : 50000 ≤ W) (hW'W : W / 2 ≤ W') (hWW : W' ≤ W) (A₀ A₁ : ℝ) :
    TernaryGoldbach.MinorArcs.oddSqSum α W' W A₀ A₁ ≤
      ⌈(A₁ - A₀) / (2 * q)⌉₊ * (q / Nat.totient q * (W / Real.log (W / (2 * q))) *
        TernaryGoldbach.MinorArcs.logSqSum W' W) := by sorry

end Helfgott
