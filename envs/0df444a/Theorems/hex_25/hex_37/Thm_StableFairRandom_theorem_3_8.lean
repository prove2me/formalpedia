-- Prove2me | Theorems.hex_25.hex_37.Thm_StableFairRandom_theorem_3_8
-- name    : StableFairRandom.theorem_3_8
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:59:12.777679+00:00
-- url     : https://prove2.me/theorems/25374c85-2cfc-5922-b739-f0bacca4d31c
-- title:
--   Theorem 3.8 — AG-stability for the induced choice functions equals doubly-strong ex ante stability
-- statement:
--   Let $(I,J,(v_k))$ be a market with $q\in\mathbb Z_{++}$, $\mathrm{dom}(v_k)\subseteq\{0,\dots,q\}^{A_k}$, $v_k(0)=0$ and every $v_k$ M♮-concave. A fractional allocation $\pi$ is AG-stable in $(I,J,(\widetilde C_k)_{k\in I\cup J})$ if and only if it is doubly-strong ex ante stable in $(I,J,(v_k)_{k\in I\cup J})$.
--
--   Differences from the source:
--   - encoding: bundle $x_k = x|_{A_k}$ with $A_i=\{i\}\times J$, $A_j=I\times\{j\}$ → worker bundle = row `x i : J → ℤ`, firm bundle = column `col x j : I → ℤ`; reason: the paper identifies $A_k$ with $k$'s potential partners (p. 5); same instances
--   - encoding: concave closure $\bar v(z)=\max\{E_\mu[v(X)] : \mu\in\Delta(\mathrm{dom}\,v), E_\mu[X]=z\}$, $-\infty$ if no lottery (eq. (1)) → `ConstrainedTrading.concaveExt v z`, an `EReal` supremum over finite convex representations of $z$ by integer points; reason: dom $v$ is finite, so the supremum is attained and equals the maximum; both are $-\infty$ off conv dom $v$
-- source:
--   Imamura and Kawase, Stable and Fair Random Allocations in a Two-Sided Discrete-Concave Market, arXiv:2606.18574v2, Theorem 3.8, p. 11

import Mathlib
import Definitions.hex_28.hex_4a.Def_StableFairRandom_Market
import Definitions.hex_0c.hex_2b.Def_StableFairRandom_AlkanGale
import Definitions.hex_1f.hex_22.Def_StableFairRandom_TieBreak

namespace StableFairRandom

/-- **Theorem 3.8** (Imamura and Kawase, arXiv:2606.18574v2, Theorem 3.8, p. 11). In a market
`(I, J, (v_k))` satisfying the standing assumptions of Section 2.1 (`q ≥ 1`,
`dom(v_k) ⊆ {0,…,q}^{A_k}`, `v_k(0) = 0`, every `v_k` M♮-concave), a fractional allocation `π`
is AG-stable in the AG-market `(I, J, (C̃_k))` if and only if it is doubly-strong ex ante stable
in `(I, J, (v_k))`.

**Formalization Note.** Stated for every `π : I → J → ℝ`; both sides include `π ∈ ℝ^A_+`
(AG-stability by Definition 3.2's domain, doubly-strong ex ante stability through
feasibility), so AG-stability does not presuppose feasibility. -/
theorem theorem_3_8 {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (M : Market I J) (hM : M.IsValid) (hMN : M.IsMNat) (π : I → J → ℝ) :
    M.agMarket.IsAGStable π ↔ M.DSEAS π := by sorry

end StableFairRandom
