-- Prove2me | Theorems.hex_48.hex_6a.Thm_AutobidInapprox_approx_single_minded
-- name    : AutobidInapprox.approx_single_minded
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:08:41.697516+00:00
-- url     : https://prove2.me/theorems/486a33cb-8d3d-54d5-8166-8fa326941008
-- title:
--   Approximate equilibria with single-minded autobidders: $(1-\beta)\,\mathrm{OPT}\le\mathrm{Wel}$
-- statement:
--   Let $I$ be a valid instance with at least one autobidder. Assume every autobidder is single-minded: for each autobidder $i$ there is an item $j_i$ with $v_{ij}=0$ for all $j\ne j_i$. Let $0\le\beta\le1$ and let $(m,x)$ be a $\beta$-approximate autobidding equilibrium (Definition 2.5). Then every allocation $y$ satisfies
--
--   $$
--   (1-\beta)\,\mathrm{Wel}(y)\;\le\;\mathrm{Wel}(x).
--   $$
--
--   Equivalently, the approximate price of anarchy is at most $1/(1-\beta)$ when all autobidders are single-minded, compared with $(2-\beta)/(1-\beta)$ in general. The factor is attained already with one item. Take two autobidders with values $1$ and $1-\beta$ and multipliers equal to $1$. The second autobidder winning the item at price $1$ is a $\beta$-approximate equilibrium of welfare $1-\beta$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.5 (p. 9) and the accounting of Proposition 2.6 (p. 9, Section A.1 p. 26)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Approximate equilibria with single-minded autobidders lose at most a `1 − β` factor**
(Definition 2.5, arXiv:2602.09110v1, p. 8, with the accounting of Proposition 2.6, p. 9). On a valid
instance with at least one autobidder in which every autobidder `i` has `v_{ij} = 0` for all items
`j` except possibly one, every `β`-approximate autobidding equilibrium `(m, x)` with `0 ≤ β ≤ 1`
satisfies `(1 − β) · Wel(y) ≤ Wel(x)` for every allocation `y`. -/
theorem approx_single_minded {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (hsm : ∀ i, ∃ j0, ∀ j, j ≠ j0 → I.val i j = 0)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (m : N → ℝ) (x y : N → S → ℝ)
    (heq : I.IsApproxEquilibrium β m x) (hy : IsAllocation y) :
    (1 - β) * I.welfare y ≤ I.welfare x := by
  sorry

end AutobidInapprox
