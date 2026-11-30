-- Prove2me | Theorems.hex_19.hex_48.Thm_NetworkEquilibriumCLS_LinearNash_Diss_bias_9
-- name    : NetworkEquilibriumCLS.LinearNash.Diss.bias_9
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T05:53:20.484508+00:00
-- url     : https://prove2.me/theorems/1948ade2-dec4-4a96-818c-02f6d7e85028
-- title:
--   Type 9 bias specification
-- statement:
--   Let $D$ be a well-formed NOR circuit (`NorCkt.WF`) with $n$ inputs, $m$ output bits and $N$ gates, let $G_C$ be the biased network `dissNet D` of the proof of Theorem 4.4.2, and let $c$ be any colouring with $c(T)\ne c(F)$. Write $\mathrm{col}(v)\in\{0,1\}$ for the colour of a node ($1$ = black = the colour of $T$). A bias entry $(t,\beta)$ on a node means: the gadget pulls the node towards the raw colour $t$ with weight $\beta$.
--
--   Bias specification of the component of Type 9: for $\kappa\in\{0,1\}$ and $0\le j\le 2N+1$, the nodes $y^\kappa_j$ and $z^\kappa_j$ each carry one bias of weight $b_9$; it pulls them to their unnatural values ($y=0$, $z=1$) iff
--   $$\kappa=0:\ C(x^0)<C(x^1)\wedge w(x^1)=\lambda^0\wedge\lambda^0\ne x^0,\qquad \kappa=1:\ C(x^0)\ge C(x^1)\wedge w(x^0)=\lambda^1\wedge\lambda^1\ne x^1,$$
--   and to their natural values ($y=1$, $z=0$) otherwise. This is the statement that the NOR circuit of the Type 9 gadget (two copies of $D$, a comparator and two equality tests) computes its specification.
--
--   **Formalization Note** Statements are about colours only, in the notation of `Definitions.Def_NetworkEquilibriumCLS_LinearNash_DissColors`. The construction differs from the dissertation only as recorded in the definition of `dissNet` (Types 8 and 15 simplified, Type 11 dropped, gadgets modelled as ideal biases with look-weight slack).
-- source:
--   T. Tscheuschner, The Complexity of Local Max-Cut, PhD dissertation, University of Paderborn, 2012 (https://digital.ub.uni-paderborn.de/hsx/download/pdf/442308), proof of Theorem 4.4.2: description of the component of Type 9, p.104

import Definitions.hex_a9.hex_3b.Def_NetworkEquilibriumCLS_LinearNash_DissColors
open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.Diss

theorem NetworkEquilibriumCLS.LinearNash.Diss.bias_9 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (h01 : c 0 ≠ c 1) :
    ∀ κ < 2, ∀ j, j ≤ 2 * D.N + 1 →
      (dissNet D).biasNbr c (vy D κ j) = [(rawCol c (!unnat9 D c κ), b9 D)] ∧
      (dissNet D).biasNbr c (vz D κ j) = [(rawCol c (unnat9 D c κ), b9 D)] := by sorry
