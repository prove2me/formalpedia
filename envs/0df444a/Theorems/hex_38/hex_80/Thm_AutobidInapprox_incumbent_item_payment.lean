-- Prove2me | Theorems.hex_38.hex_80.Thm_AutobidInapprox_incumbent_item_payment
-- name    : AutobidInapprox.incumbent_item_payment
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:46:20.378972+00:00
-- url     : https://prove2.me/theorems/38801f5a-ecfd-5bd9-af17-69949a083f60
-- title:
--   Payment for the incumbent clause item is at most $(1+\varepsilon)x$
-- statement:
--   This is the payment bound (18) used in the proof of Theorem 4.9: a winner never pays more than its own bid, so the clause autobidder pays at most $1+\varepsilon$ per unit of the incumbent clause item.
--
--   Consider an autobidding instance with value matrix $v$ and multiplier cap $M$. Fix multipliers $m$, an autobidder $i$ with $0\le m_i\le M$, and an item $j$ with $v_{ij}\ge 0$. The bid of $i$ on $j$ is $b_{ij}=m_i v_{ij}$, and $p_{ij}$ denotes the highest competing bid, which is the price $i$ pays per unit when it wins. Let $x\ge 0$ be the fraction of $j$ that $i$ obtains, and assume that $i$ is a top bidder on $j$ whenever $x>0$. Then:
--
--   1. The payment is at most the bid:
--   $$x\,p_{ij}\le x\,b_{ij}.$$
--
--   2. If moreover $M>0$ and $v_{ij}=(1+\varepsilon)/M$, as for the clause autobidder's incumbent clause item, then
--   $$x\,p_{ij}\le (1+\varepsilon)\,x.$$
--
--   In the proof of Theorem 4.9 this bound controls the clause autobidder's spending on its incumbent item in every round, which is one ingredient of its budget bookkeeping.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Theorem 4.9, p. 35, bound (18)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Payment for the incumbent clause item** (arXiv:2602.09110v1, proof of Theorem 4.9, p. 35,
bound (18)). A winner pays at most its own bid: if autobidder `i` obtains a fraction `x ≥ 0` of item
`j` only when it is a top bidder, then `x · p ≤ x · m_i v_{ij}`. In particular the clause autobidder,
which values the incumbent clause item at `(1+ε)/M` and uses a multiplier `m_i ≤ M`, pays at most
`(1+ε) x` for it in every round. -/
theorem incumbent_item_payment {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (m : N → ℝ) (i : N) (j : S) (x : ℝ) (hx : 0 ≤ x) (htop : 0 < x → I.IsTopBid m i j)
    (hm0 : 0 ≤ m i) (hmM : m i ≤ I.M) (hv : 0 ≤ I.val i j) :
    x * I.highestOther m i j ≤ x * I.bid m i j ∧
      (∀ ε : ℝ, 0 < I.M → I.val i j = (1 + ε) / I.M → x * I.highestOther m i j ≤ (1 + ε) * x) := by
  sorry

end AutobidInapprox
