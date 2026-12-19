-- Prove2me | Theorems.hex_0a.hex_89.Thm_AutobidInapprox_clause_bid_lower
-- name    : AutobidInapprox.clause_bid_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T13:13:49.942758+00:00
-- url     : https://prove2.me/theorems/0a89a0dd-c87d-510b-a6cb-5d0b8244e1c2
-- title:
--   The clause autobidder bids at least $1-\mu$ on the incumbent clause item
-- statement:
--   This is the opening observation in the proof of Theorem 4.9 (p. 34): Item 2 of Definition 4.7 implies that the clause autobidder always bids at least $1-\mu$ for the corresponding incumbent clause item.
--
--   Consider an autobidding instance with multiplier cap $M>0$, and let $\varepsilon,\mu\in\mathbb R$ with $1+\varepsilon>0$. Let $i$ be the clause autobidder and $j$ its incumbent clause item, valued at
--   $$v_{ij}=\frac{1+\varepsilon}{M}.$$
--   Suppose the multiplier of $i$ is at least the safe multiplier of Item 2 of Definition 4.7,
--   $$m_i\ \ge\ m_{{\rm safe},C}=\frac{(1-\mu)M}{1+\varepsilon}.$$
--   Then:
--
--   1. the bid of $i$ on $j$ satisfies $m_i v_{ij}\ge 1-\mu$;
--
--   2. for every other autobidder $i'\ne i$, the highest competing bid on $j$ faced by $i'$ is at least $1-\mu$.
--
--   In the proof of Theorem 4.9, the second item says that the incumbent clause autobidder pays at least $1-\mu$ per unit of the incumbent clause item in every round. This is the source of the term $\mu t_1$ in its approximate RoS inequality.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Theorem 4.9, p. 34 ('Item 2 of Definition 4.7 implies that the clause autobidder always bids at least 1 - mu for the corresponding incumbent clause item. In particular, m_safe,C = (1 - mu) M/(1 + eps)')

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The clause autobidder bids at least `1 − μ` on the incumbent clause item**
(arXiv:2602.09110v1, proof of Theorem 4.9, p. 34). If the clause autobidder `i` values the incumbent
clause item `j` at `(1+ε)/M` and its multiplier is at least `m_{safe,C} = (1 − μ) M/(1+ε)` (Item 2
of Definition 4.7), then its bid `m_i v_{ij}` is at least `1 − μ`. Consequently every other autobidder
faces a highest competing bid of at least `1 − μ` on that item, so the incumbent clause autobidder
pays at least `1 − μ` per unit it wins. -/
theorem clause_bid_lower {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    (i : N) (j : S) (ε μ : ℝ) (hε : 0 < 1 + ε) (hM : 0 < I.M)
    (hv : I.val i j = (1 + ε) / I.M) (hsafe : (1 - μ) * I.M / (1 + ε) ≤ m i) :
    1 - μ ≤ I.bid m i j ∧
      (∀ i', i' ≠ i → 1 - μ ≤ I.highestOther m i' j) := by
  sorry

end AutobidInapprox
