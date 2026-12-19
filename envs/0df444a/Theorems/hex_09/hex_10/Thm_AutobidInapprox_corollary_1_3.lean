-- Prove2me | Theorems.hex_09.hex_10.Thm_AutobidInapprox_corollary_1_3
-- name    : AutobidInapprox.corollary_1_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T16:18:23.694797+00:00
-- url     : https://prove2.me/theorems/0910f537-5c94-562e-b589-363174244985
-- title:
--   Corollary 1.3: computing non-trivial autobidding equilibria is NP-hard
-- statement:
--   **Computing non-trivial autobidding equilibria is NP-hard.**
--
--   Consider plain autobidding instances (second-price auctions, return-on-spend constraints with $\tau_i = 1$, no budgets and no reserve prices), encoded as bit strings. For such an instance $I$ write
--
--   $$
--   W_{\min}(I) \;=\; \inf\{\, \mathrm{LWel}(x) \;:\; (m, x) \text{ is an autobidding equilibrium of } I \,\}
--   $$
--
--   for the lowest welfare of an autobidding equilibrium (Definition 2.1). Call an equilibrium $(m,x)$ **$\varepsilon$-non-trivial** if
--
--   $$
--   \mathrm{LWel}(x) \;\ge\; (1+\varepsilon)\, W_{\min}(I).
--   $$
--
--   For every constant $\varepsilon \in (0,1)$ it is NP-hard (via polynomial-time many-one reductions from every language in NP) to decide, given $I$, whether an $\varepsilon$-non-trivial autobidding equilibrium exists. Formally, the promise problem whose YES instances are the encodings of valid plain instances admitting an $\varepsilon$-non-trivial equilibrium, and whose NO instances are the encodings of valid plain instances admitting none, is NP-hard.
--
--   This is the analogue, for autobidding equilibria, of the Barman–Ligett hardness of computing non-trivial coarse correlated equilibria in succinct games. Together with the price-of-anarchy bound $2$ (Proposition 2.6), it shows that even improving marginally on the worst equilibrium is intractable.
--
--   **Formalization Note** The restriction $\varepsilon < 1$ is implicit in the source: by Proposition 2.6 every equilibrium has welfare at least half the optimum, so the ratio between any two equilibria is at most $2$ and the notion is only meaningful for $\varepsilon < 1$. The lowest welfare is the infimum over all equilibria, written `sInf`. Instances are `Code`s with `Code.Valid` (no signals), as in Corollary 3.15.
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, Corollary 1.3, p. 5 (with the discussion after Theorem 1.2, p. 2)

import Mathlib
import Definitions.hex_63.hex_4f.Def_AutobidInapprox_Problems

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Corollary 1.3** (arXiv:2602.09110v1, p. 5). For every constant `ε ∈ (0, 1)`, it is NP-hard to
decide, for a plain instance, whether there exists a *non-trivial* autobidding equilibrium: one whose
welfare is at least `1 + ε` times the lowest welfare of an autobidding equilibrium
(the infimum of the welfares of all equilibria). -/
theorem corollary_1_3 (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    PromiseNPHard
      {w | ∃ c : Code, c.Valid ∧ w = c.enc ∧ ∃ m x, c.inst.IsEquilibrium m x ∧
        (1 + ε) * sInf {v | ∃ m' x', c.inst.IsEquilibrium m' x' ∧ v = c.inst.welfare x'} ≤
          c.inst.welfare x}
      {w | ∃ c : Code, c.Valid ∧ w = c.enc ∧ ¬ ∃ m x, c.inst.IsEquilibrium m x ∧
        (1 + ε) * sInf {v | ∃ m' x', c.inst.IsEquilibrium m' x' ∧ v = c.inst.welfare x'} ≤
          c.inst.welfare x} := by sorry

end AutobidInapprox
