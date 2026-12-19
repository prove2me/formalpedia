-- Prove2me | Theorems.hex_41.hex_10.Thm_AutobidInapprox_gap_needs_large_cap
-- name    : AutobidInapprox.gap_needs_large_cap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:11:01.158268+00:00
-- url     : https://prove2.me/theorems/41109dc0-98c9-5a5d-a205-489841843003
-- title:
--   A welfare gap $2-\varepsilon$ needs multiplier cap $M\ge1/\varepsilon$
-- statement:
--   Let $I$ be an instance with at least one autobidder, nonnegative values, no reserve prices, and multiplier cap $M$. Let $(m,x)$ be an autobidding equilibrium (Definition 2.1) with positive welfare, and let $\varepsilon>0$. If
--
--   $$
--   (2-\varepsilon)\cdot\mathrm{Wel}(x)\;\le\;\sup_{x^*}\mathrm{Wel}(x^*),
--   $$
--
--   then
--
--   $$
--   M\;\ge\;\frac1\varepsilon .
--   $$
--
--   The paper stresses that the price-of-anarchy bound $2$ precisely matches the inapproximability threshold $2-\varepsilon$ of Theorem 3.14. This theorem quantifies the role of the multiplier cap in that match. Any instance, and in particular any instance produced by a reduction, that has an equilibrium losing a factor close to $2$ must allow multipliers as large as $1/\varepsilon$. Consequently, reductions establishing a welfare gap $2-\varepsilon$ need caps of order $1/\varepsilon$; the paper's constructions use caps such as $M=(1+\epsilon)/\delta$ and $M=1/\epsilon$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), PoA/inapproximability connection on pp. 2 and 7, Proposition 2.6 (p. 9), Theorem 3.14 (p. 17)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **A welfare gap `2 − ε` needs multiplier cap at least `1/ε`** (on the connection between the
price of anarchy and the inapproximability threshold, arXiv:2602.09110v1, p. 2: "This matches the PoA
bound of 2", and p. 7: "the price of anarchy bound precisely matches" the hardness threshold; the
reduction behind Theorem 3.14, p. 17, produces equilibria whose welfare is about a `1/(2 − ε)`
fraction of the optimum). On an instance with nonnegative values, no reserve prices and at least one autobidder, if
some autobidding equilibrium `(m, x)` with positive welfare satisfies
`(2 − ε) · Wel(x) ≤ sup_{x*} Wel(x*)` for some `ε > 0`, then the multiplier cap satisfies
`M ≥ 1/ε`. -/
theorem gap_needs_large_cap {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) (ε : ℝ) (hε : 0 < ε)
    (hW : 0 < I.welfare x) (hgap : (2 - ε) * I.welfare x ≤ I.optAllocWelfare) :
    1 / ε ≤ I.M := by
  sorry

end AutobidInapprox
