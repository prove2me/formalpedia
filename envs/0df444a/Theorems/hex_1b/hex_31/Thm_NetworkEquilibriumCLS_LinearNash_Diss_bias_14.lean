-- Prove2me | Theorems.hex_1b.hex_31.Thm_NetworkEquilibriumCLS_LinearNash_Diss_bias_14
-- name    : NetworkEquilibriumCLS.LinearNash.Diss.bias_14
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T05:53:11.988928+00:00
-- url     : https://prove2.me/theorems/1b31862a-8486-41f8-b6e1-df5f298eeb39
-- title:
--   Type 14 bias specification
-- statement:
--   Let $D$ be a well-formed NOR circuit (`NorCkt.WF`) with $n$ inputs, $m$ output bits and $N$ gates, let $G_C$ be the biased network `dissNet D` of the proof of Theorem 4.4.2, and let $c$ be any colouring with $c(T)\ne c(F)$. Write $\mathrm{col}(v)\in\{0,1\}$ for the colour of a node ($1$ = black = the colour of $T$). A bias entry $(t,\beta)$ on a node means: the gadget pulls the node towards the raw colour $t$ with weight $\beta$.
--
--   Bias specification of the component of Type 14: for $\kappa\in\{0,1\}$ and $1\le i\le m$, with weight $b_{14}$,
--   $$u^\kappa_{i,14}\leftarrow y^\kappa_{2i-1}\wedge\alpha^\kappa_{i,1}\wedge\alpha^\kappa_{i,2},\qquad u^\kappa_{i,13}\leftarrow\text{the opposite},$$
--   $$u^\kappa_{i,15}\leftarrow y^\kappa_{2(m+i)-1}\wedge(\neg\alpha^\kappa_{m+i,1}\vee\neg\alpha^\kappa_{m+i,2}),\qquad u^\kappa_{i,16}\leftarrow\text{the opposite}.$$
--
--   **Formalization Note** Statements are about colours only, in the notation of `Definitions.Def_NetworkEquilibriumCLS_LinearNash_DissColors`. The construction differs from the dissertation only as recorded in the definition of `dissNet` (Types 8 and 15 simplified, Type 11 dropped, gadgets modelled as ideal biases with look-weight slack).
-- source:
--   T. Tscheuschner, The Complexity of Local Max-Cut, PhD dissertation, University of Paderborn, 2012 (https://digital.ub.uni-paderborn.de/hsx/download/pdf/442308), proof of Theorem 4.4.2: description of the component of Type 14, pp.105–106

import Definitions.hex_a9.hex_3b.Def_NetworkEquilibriumCLS_LinearNash_DissColors
open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.Diss

theorem NetworkEquilibriumCLS.LinearNash.Diss.bias_14 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (h01 : c 0 ≠ c 1) :
    ∀ κ < 2, ∀ i, 1 ≤ i → i ≤ D.m →
      (dissNet D).biasNbr c (vu D κ i 14) =
        [(rawCol c (BNet.blk c (vy D κ (2 * i - 1)) && BNet.blk c (vg D κ i 1) && BNet.blk c (vg D κ i 2)), b14 D)] ∧
      (dissNet D).biasNbr c (vu D κ i 13) =
        [(rawCol c (!(BNet.blk c (vy D κ (2 * i - 1)) && BNet.blk c (vg D κ i 1) && BNet.blk c (vg D κ i 2))), b14 D)] ∧
      (dissNet D).biasNbr c (vu D κ i 15) =
        [(rawCol c (BNet.blk c (vy D κ (2 * (D.m + i) - 1)) &&
          !(BNet.blk c (vg D κ (D.m + i) 1) && BNet.blk c (vg D κ (D.m + i) 2))), b14 D)] ∧
      (dissNet D).biasNbr c (vu D κ i 16) =
        [(rawCol c (!(BNet.blk c (vy D κ (2 * (D.m + i) - 1)) &&
          !(BNet.blk c (vg D κ (D.m + i) 1) && BNet.blk c (vg D κ (D.m + i) 2)))), b14 D)] := by sorry
