-- Prove2me | Theorems.hex_2f.hex_a4.Thm_AutobidInapprox_rational_approx_equilibrium_exists
-- name    : AutobidInapprox.rational_approx_equilibrium_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:42:10.878673+00:00
-- url     : https://prove2.me/theorems/2fa47d4f-9ac9-5da3-b9b9-f562c5077b0a
-- title:
--   Rational $\beta$-approximate autobidding equilibria always exist (rational $M$)
-- statement:
--   Exact autobidding equilibria may require irrational multipliers (footnote 5), which motivates the relaxation of Definition 2.5. This result shows that the relaxation fixes the issue in general: approximate equilibria with rational data always exist.
--
--   **Setting.** Consider $n \ge 1$ autobidders and $k$ items sold in parallel second-price auctions without reserve prices. Values satisfy $v_{ij} \ge 0$, and the multiplier cap $M \ge 1$ is a rational number. Let $\beta > 0$.
--
--   **Statement.** There exist rational multipliers $\boldsymbol m \in ([1, M]\cap\mathbb Q)^n$ and a rational allocation $\boldsymbol x \in ([0,1]\cap\mathbb Q)^{n\times k}$ forming a $\beta$-approximate autobidding equilibrium (Definition 2.5):
--
--   1. if $x_{ij} > 0$, then $m_i v_{ij} \ge (1-\beta)\, m_{i'} v_{i'j}$ for every $i'$;
--   2. $\sum_i x_{ij} = 1$ for every item $j$;
--   3. with $p_{ij} = \max_{i'\ne i} m_{i'}v_{i'j}$, every autobidder satisfies
--   $$
--   \sum_j x_{ij} v_{ij} \;\ge\; (1-\beta) \sum_j x_{ij} p_{ij} ;
--   $$
--   4. if $m_i < M$, then
--   $$
--   \sum_j x_{ij} v_{ij} \le (1+\beta) \sum_j x_{ij} p_{ij} .
--   $$
--
--   **Role.** This generalizes the [single-instance example](p2m:theorem/2d7ad126-1b6d-5ab8-8cf9-410c99d15986) of rational approximate equilibria to every instance. The approximate notion therefore always has finitely representable solutions, which is what makes it suitable as a search problem in the hardness results for approximate equilibria. The hypothesis that $M$ is rational cannot be dropped. With a single autobidder that values one item positively and the cap $M = \sqrt 2$, any rational multiplier is below $M$, so approximate maximal pacing would require a positive value to be at most $(1+\beta)\cdot 0$.
--
--   **Formalization Note.** Multipliers and allocations are functions into `ℚ`, cast to `ℝ` in `IsApproxEquilibrium`.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, p. 9: footnote 5 and the motivation of Definition 2.5; Proposition 2.4 (p. 8)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

namespace AutobidInapprox

/-- **Rational `β`-approximate autobidding equilibria always exist** (arXiv:2602.09110v1, p. 9:
footnote 5 and the motivation of Definition 2.5). For every instance with at least one autobidder,
no reserve prices, nonnegative values and a rational cap `M ≥ 1`, and for every `β > 0`, there is a
`β`-approximate autobidding equilibrium (Definition 2.5) whose multipliers and allocations are all
rational numbers. -/
theorem rational_approx_equilibrium_exists {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve) (Mq : ℚ) (hMq : I.M = Mq)
    (β : ℝ) (hβ : 0 < β) :
    ∃ (m : N → ℚ) (x : N → S → ℚ),
      I.IsApproxEquilibrium β (fun i => (m i : ℝ)) (fun i j => (x i j : ℝ)) := by
  sorry

end AutobidInapprox
