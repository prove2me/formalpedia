-- Prove2me | Theorems.hex_26.hex_28.Thm_JLPotAB_ab_gamma_fresh
-- name    : JLPotAB.ab_gamma_fresh
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:13:11.312543+00:00
-- url     : https://prove2.me/theorems/26288f44-a222-4483-a38a-c4753f76c2b5
-- title:
--   Coupling bound for potentials monotone in the highest value
-- statement:
--   Setting as in `JLPot_Framework`: independent (value, bid) laws $\mu_j$, $j\in\{0,\dots,n\}$, bid CDFs $B_j$, highest-bid CDF $F=\prod_j B_j$, and a level $g\ge0$ above which the regularity package `Reg μ g V` holds. For a profile $y$ write $M(y)=\max_j v_j$ and $b^*(y)=\max_j b_j$; $y[w\leftarrow p]$ replaces coordinate $w$ of $y$ by $p$. The hazard rates are $r_w(b)=B_w'(b)/B_w(b)$ (`rate`), $S(b)=\sum_w r_w(b)$ (`srate`), and $\ell(b)=b+1/S(b)$ (`ell`).
--
--   Let $\varphi:\mathbb R\times\mathbb R\to[0,\infty]$ be measurable with $m\mapsto\varphi(b,m)$ nondecreasing for each $b$. Then for every bidder $w$,
--   $$\int_{(g,\infty)} r_w(b)\,\mathbb E_y\big[\mathbf 1\{b^*(y)\le b\}\,\varphi(b,M(y))\big]\,db\le\int_{\{b>g\}}\mathbb E_y\Big[\mathbf 1\{b^*(y')\le b\}\,\varphi\big(b^*(y'),M(y')\big)\Big]d\mu_w(p),\quad y'=y[w\leftarrow p].$$
--
--   This is the coupling step of the potential argument: the fresh type of $w$ bidding at most $b$ is dominated in value by the type that actually bids $b$.
-- source:
--   Jin, Lu: The Price of Anarchy of First Price Auctions, arXiv:2207.01761; step of our potential-function proof of the main theorem (Dutch-auction loss accounting)

import Mathlib
import Definitions.hex_1f.hex_c7.Def_JLPot_Framework
import Definitions.hex_e0.hex_60.Def_JLPot_AB

open MeasureTheory Set

namespace JLPotAB
open JLPot

theorem ab_gamma_fresh {n : ℕ} (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (g V : ℝ) (h : Reg μ g V)
    (w : Fin (n + 1)) (φ : ℝ → ℝ → ENNReal) (hφ : Measurable (Function.uncurry φ))
    (hmono : ∀ b, Monotone (φ b)) :
    ∫⁻ b in Ioi g, ENNReal.ofReal (rate μ w b) *
      ∫⁻ y, (if maxBid y ≤ b then φ b (maxVal y) else 0) ∂(Measure.pi μ) ≤
    ∫⁻ p, (if g < p.2 then ∫⁻ y, (if maxBid (Function.update y w p) ≤ p.2 then
        φ (maxBid (Function.update y w p)) (maxVal (Function.update y w p)) else 0)
        ∂(Measure.pi μ) else 0) ∂(μ w) := by sorry

end JLPotAB
