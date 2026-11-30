-- Prove2me | Theorems.hex_24.hex_d1.Thm_JLPotAB_ab_lhs
-- name    : JLPotAB.ab_lhs
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:13:05.044355+00:00
-- url     : https://prove2.me/theorems/24d1d326-2050-51c7-ac55-074a199d0605
-- title:
--   Welfare loss above the bottom level as a sum over winners
-- statement:
--   Setting as in `JLPot_Framework`: independent (value, bid) laws $\mu_j$, $j\in\{0,\dots,n\}$, bid CDFs $B_j$, highest-bid CDF $F=\prod_j B_j$, and a level $g\ge0$ above which the regularity package `Reg μ g V` holds. For a profile $y$ write $M(y)=\max_j v_j$ and $b^*(y)=\max_j b_j$; $y[w\leftarrow p]$ replaces coordinate $w$ of $y$ by $p$. The hazard rates are $r_w(b)=B_w'(b)/B_w(b)$ (`rate`), $S(b)=\sum_w r_w(b)$ (`srate`), and $\ell(b)=b+1/S(b)$ (`ell`).
--
--   The welfare loss above $g$ is bounded by a sum over the winning bidder $w$:
--   $$\Big(\mathbb E\big[M\,\mathbf 1\{b^*>g\}\big]-\sum_j\mathbb E_{(v,b)\sim\mu_j}\big[v\,G_j(b)\mathbf 1\{b>g\}\big]\Big)^+\le\sum_w\int_{\{b>g\}}\mathbb E_y\Big[\mathbf 1\{b^*(y[w\leftarrow p])\le b\}\,\big(M(y[w\leftarrow p])-v\big)^+\Big]\,d\mu_w(p),$$
--   where $p=(v,b)$ and $y\sim\prod_j\mu_j$ is an independent profile.
-- source:
--   Jin, Lu: The Price of Anarchy of First Price Auctions, arXiv:2207.01761; step of our potential-function proof of the main theorem (Dutch-auction loss accounting)

import Mathlib
import Definitions.hex_1f.hex_c7.Def_JLPot_Framework
import Definitions.hex_e0.hex_60.Def_JLPot_AB

open MeasureTheory Set

namespace JLPotAB
open JLPot

theorem ab_lhs {n : ℕ} (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (g V : ℝ) (h : Reg μ g V) :
    ENNReal.ofReal ((∫ x, (if g < maxBid x then maxVal x else 0) ∂(Measure.pi μ)) -
      ∑ j, ∫ p, (if g < p.2 then p.1 * compCDF μ j p.2 else 0) ∂(μ j)) ≤
    ∑ w, ∫⁻ p, (if g < p.2 then ∫⁻ y, (if maxBid (Function.update y w p) ≤ p.2 then
        ENNReal.ofReal (maxVal (Function.update y w p) - p.1) else 0) ∂(Measure.pi μ)
        else 0) ∂(μ w) := by sorry

end JLPotAB
