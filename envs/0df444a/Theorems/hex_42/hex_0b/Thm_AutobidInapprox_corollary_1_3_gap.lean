-- Prove2me | Theorems.hex_42.hex_0b.Thm_AutobidInapprox_corollary_1_3_gap
-- name    : AutobidInapprox.corollary_1_3_gap
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-19T16:39:56.562871+00:00
-- url     : https://prove2.me/theorems/420ba433-cd2c-5cd3-b3e8-bfdc08adfef7
-- title:
--   Gap form of Corollary 1.3: equilibrium welfare spread $2-\varepsilon$ vs $1+\varepsilon$
-- statement:
--   Consider plain autobidding instances (second-price auctions, return-on-spend constraints with $\tau_i=1$, no budgets, no reserve prices), encoded as bit strings. For an instance $I$ let
--
--   $$
--   W_{\min}(I)=\inf\{\mathrm{LWel}(x):(m,x)\text{ is an autobidding equilibrium of } I\}
--   $$
--
--   be the lowest equilibrium welfare. For every constant $\varepsilon\in(0,1/2)$ the following promise problem is NP-hard:
--
--   1. **YES:** some equilibrium $(m,x)$ has $\mathrm{LWel}(x)\ge (2-\varepsilon)\,W_{\min}(I)$;
--   2. **NO:** every equilibrium $(m,x)$ has $\mathrm{LWel}(x)\le (1+\varepsilon)\,W_{\min}(I)$.
--
--   By the price-of-anarchy bound (Proposition 2.6) the ratio between the welfares of any two equilibria is at most $2$. So this is the strongest possible gap version of Corollary 1.3: it is NP-hard to tell instances whose equilibria are all essentially equally good from instances where the best equilibrium is essentially twice as good as the worst.
--
--   **Formalization Note** The lowest welfare is the infimum `sInf` over all equilibria. Instances are `Code`s with `Code.Valid`, as in Corollary 3.15.
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, Corollary 1.3, p. 5, and Proposition 2.6, p. 9 (strengthened gap form)

import Mathlib
import Definitions.hex_63.hex_4f.Def_AutobidInapprox_Problems

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Gap form of Corollary 1.3** (arXiv:2602.09110v1, p. 5, Corollary 1.3, strengthened to the
price-of-anarchy gap). For every `ε ∈ (0, 1/2)` it is NP-hard to distinguish plain instances having
an equilibrium whose welfare is at least `2 - ε` times the lowest equilibrium welfare from plain
instances in which every equilibrium's welfare is at most `1 + ε` times the lowest. -/
theorem corollary_1_3_gap (ε : ℝ) (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    PromiseNPHard
      {w | ∃ c : Code, c.Valid ∧ w = c.enc ∧ ∃ m x, c.inst.IsEquilibrium m x ∧
        (2 - ε) * sInf {v | ∃ m' x', c.inst.IsEquilibrium m' x' ∧ v = c.inst.welfare x'} ≤
          c.inst.welfare x}
      {w | ∃ c : Code, c.Valid ∧ w = c.enc ∧ ∀ m x, c.inst.IsEquilibrium m x →
        c.inst.welfare x ≤
          (1 + ε) * sInf {v | ∃ m' x', c.inst.IsEquilibrium m' x' ∧ v = c.inst.welfare x'}} := by sorry

end AutobidInapprox
