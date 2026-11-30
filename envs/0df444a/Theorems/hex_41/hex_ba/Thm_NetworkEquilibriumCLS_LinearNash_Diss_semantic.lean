-- Prove2me | Theorems.hex_41.hex_ba.Thm_NetworkEquilibriumCLS_LinearNash_Diss_semantic
-- name    : NetworkEquilibriumCLS.LinearNash.Diss.semantic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:40:50.84671+00:00
-- url     : https://prove2.me/theorems/41bacb0d-20b0-5ce1-814c-a4946b362d6c
-- title:
--   Robust local optima of $G_C$ decode to Circuit-Flip optima (Tscheuschner, Thm 4.4.2 analysis)
-- statement:
--   Let $D$ be a NOR circuit in the normal form of p.98: well formed (`NorCkt.WF`) and satisfying the specification (`NorCkt.Spec`). Let $G_C$ be the biased network `dissNet D` built from it in the proof of Theorem 4.4.2. Let $c$ be a colouring that is a **robust local optimum** of $G_C$ (`BNet.RobustOpt`): $T$ and $F$ get different colours, and every core vertex is happy with respect to its core edges and the ideal biases of the gadgets of Types 8–15, up to the total weight of the gadget edges reading it.
--
--   Let $s$ be the decoded input `dissDecode D c`, where bit $k$ is $1$ iff the node $x^0_k$ has a colour different from $F$. Then $s$ has length $n$, and $s$ is a local optimum of Circuit-Flip:
--   $$D(s')\le D(s)\qquad\text{for every one-bit flip } s' \text{ of } s.$$
--
--   This is the semantic core of the PLS-completeness proof of Local Max-Cut via Circuit-Flip: the lemma chain 4.4.3–4.4.25 and the final case analysis of pp.115–118. In the final state, both copies hold the same input $x^0=x^1$ with $C(x^0)=C(x^1)$, and the better-neighbour vector $w(x^0)$ equals $x^0$.
-- source:
--   T. Tscheuschner, The Complexity of Local Max-Cut, PhD dissertation, University of Paderborn, 2012 (https://digital.ub.uni-paderborn.de/hsx/download/pdf/442308), proof of Theorem 4.4.2: Lemmas 4.4.3 (p.106), 4.4.6–4.4.8 (pp.107–109), 4.4.9–4.4.15 (pp.109–110), 4.4.16–4.4.25 (pp.111–115) and the concluding case analysis (pp.115–118)

import Mathlib
import Definitions.hex_e1.hex_1e.Def_NetworkEquilibriumCLS_LinearNash_DissNet

theorem NetworkEquilibriumCLS.LinearNash.Diss.semantic (D : NetworkEquilibriumCLS.LinearNash.NorCkt)
    (hW : D.WF) (hS : D.Spec) (c : ℕ → Bool)
    (hc : (NetworkEquilibriumCLS.LinearNash.Diss.dissNet D).RobustOpt c) :
    (NetworkEquilibriumCLS.LinearNash.Diss.dissDecode D c).length = D.n ∧
      ∀ j < D.n, D.value (NetworkEquilibriumCLS.LinearNash.flipBit (NetworkEquilibriumCLS.LinearNash.Diss.dissDecode D c) j) ≤
        D.value (NetworkEquilibriumCLS.LinearNash.Diss.dissDecode D c) := by sorry
