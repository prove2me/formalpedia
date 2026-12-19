-- Prove2me | Theorems.hex_03.hex_6c.Thm_AutobidInapprox_existence_no_competition
-- name    : AutobidInapprox.existence_no_competition
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:26:15.989393+00:00
-- url     : https://prove2.me/theorems/036cd790-e76e-5b97-831c-213447fdca6c
-- title:
--   Existence of autobidding equilibria without competition: $m\equiv M$, zero prices
-- statement:
--   This is a constructive special case of Proposition 2.4 (existence of autobidding equilibria).
--
--   Let $I$ be a valid plain instance: values $v_{ij}\ge0$, $M\ge1$, and no reserve prices or signals. Suppose each item $j$ is valued by at most one autobidder $w(j)$, i.e. $v_{ij}=0$ for all $i\ne w(j)$. Then the pair
--   $$m_i=M\ \text{ for all } i,\qquad x_{ij}=\begin{cases}1&i=w(j),\\0&\text{otherwise},\end{cases}$$
--   is an autobidding equilibrium of $I$, and every winner pays price $0$.
--
--   Without competition, the highest competing bid on item $j$ is $M\cdot0=0$. Each autobidder wins its items for free, so its RoS constraint holds trivially, and maximal pacing is vacuous at $m_i=M$.
--
--   This complements `existence_M_one`, where the multipliers are forced to equal $1$. Together they show that the difficulty of computing (good) equilibria comes from competition on items combined with a nontrivial multiplier range.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Proposition 2.4 (p. 8), special case of Definition 2.1 with a single valuer per item

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model

namespace AutobidInapprox

/-- **Existence without competition** (a special case of Proposition 2.4 of arXiv:2602.09110v1,
p. 8). On a valid plain instance in which every item `j` is valued only by one autobidder `w j`
(`v_{ij} = 0` for `i ≠ w j`), maximal multipliers `m ≡ M` together with the allocation giving each
item to `w j` form an autobidding equilibrium, and every price is `0`. -/
theorem existence_no_competition {N S : Type} [Fintype N] [Fintype S] [DecidableEq N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve)
    (w : S → N) (hw : ∀ j i, i ≠ w j → I.val i j = 0) :
    I.IsEquilibrium (fun _ => I.M) (fun i j => if i = w j then 1 else 0) ∧
      ∀ j, I.price (fun _ => I.M) (w j) j = 0 := by sorry

end AutobidInapprox
