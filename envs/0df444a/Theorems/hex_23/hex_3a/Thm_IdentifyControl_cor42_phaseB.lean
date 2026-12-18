-- Prove2me | Theorems.hex_23.hex_3a.Thm_IdentifyControl_cor42_phaseB
-- name    : IdentifyControl.cor42_phaseB
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:44:56.976835+00:00
-- url     : https://prove2.me/theorems/233a37be-b9da-525f-bea8-50667884e8d8
-- title:
--   Corollary 4.2, phase B: greedy basis and optimal identifying set
-- statement:
--   **Phase B of the algorithm of Corollary 4.2.** Let $G = (V, E)$ be a digraph given as a `DigraphInst` with $n$ nodes and $m$ arcs, let $s, t \in V$ and $w \in \mathbb{R}^E$. Write $a \rightsquigarrow b$ when node $b$ is reachable from node $a$ in $G$ (reflexive–transitive closure of the arc relation). Suppose a memory $(R, N)$ has the layout $\mathrm{Lay}$ of `Def_IdentifyControl_Cor42Program` for the input `graphInput G s t w` (base address $A = 64(m+n)$). Suppose also that for every arc $e$ the flag $N[\mathrm{DBa}+e]$ is positive if and only if
--   $$s \rightsquigarrow t \quad\text{and}\quad \bigl( (s \rightsquigarrow \mathrm{tail}(e) \text{ and } \mathrm{head}(e) \rightsquigarrow t) \text{ or } \mathrm{head}(e) \rightsquigarrow \mathrm{tail}(e) \bigr).$$
--
--   Run the compiled program $P_{42}$ from address $\mathrm{size}(\mathrm{progA})$ (the start of phase B) on this memory. Then after some number $T$ of steps
--
--   $$T \le (7m + 6) + \bigl(m(m(28n+40) + 22n + 82) + 2\bigr) + (24m + 100)$$
--
--   the program counter is past the end of $P_{42}$ (so the program has halted), and the set
--   $$O = \{ e \in E : N'[e] \neq 0 \}$$
--   read from the final index memory $N'$ is an identifying set for $X^{\mathrm{flow}}_{G,s,t}$ of minimum weight: $\sum_{e \in O} w_e \le \sum_{e \in S'} w_e$ for every identifying set $S'$.
--
--   Phase B is the greedy algorithm on the matroid of Theorem 4.1. It computes a maximum-weight set $J$ of flagged arcs whose incidence vectors $\chi_{\mathrm{head}(e)} - \chi_{\mathrm{tail}(e)}$ are linearly independent, and outputs every arc outside $J$ that is flagged or has negative weight.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, Theorem 4.1 and the discussion before Corollary 4.2, pp. 9-10 (PDF 10-11); Corollary 4.2, p. 10. Phase B of the algorithm described there.

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding
import Definitions.hex_8e.hex_d5.Def_IdentifyControl_RealRAM
import Definitions.hex_03.hex_f8.Def_IdentifyControl_RAMInputs
import Definitions.hex_b0.hex_a1.Def_IdentifyControl_Cor42Program

set_option autoImplicit false

namespace IdentifyControl

theorem cor42_phaseB (G : DigraphInst) (s t : Fin G.n) (w : Fin G.arcs.length → ℝ) (u : ICRAM.Mem)
    (hL : IC42P.Lay G.n G.arcs.length (64 * (G.arcs.length + G.n)) s.val t.val
      (fun e => (graphInput G s t w).1.getD (4 + e) 0)
      (fun e => (graphInput G s t w).1.getD (4 + G.arcs.length + e) 0)
      (fun e => (graphInput G s t w).2.getD e 0) u)
    (hD : ∀ e : Fin G.arcs.length,
      0 < u.N (IC42P.DBa G.n G.arcs.length (64 * (G.arcs.length + G.n)) + e.val) ↔
        (Relation.ReflTransGen (fun a b => ∃ f, G.toDigraph.tail f = a ∧ G.toDigraph.head f = b)
            s t ∧
          ((Relation.ReflTransGen (fun a b => ∃ f, G.toDigraph.tail f = a ∧ G.toDigraph.head f = b)
              s (G.toDigraph.tail e) ∧
            Relation.ReflTransGen (fun a b => ∃ f, G.toDigraph.tail f = a ∧ G.toDigraph.head f = b)
              (G.toDigraph.head e) t) ∨
           Relation.ReflTransGen (fun a b => ∃ f, G.toDigraph.tail f = a ∧ G.toDigraph.head f = b)
              (G.toDigraph.head e) (G.toDigraph.tail e)))) :
    ∃ (T : ℕ) (u' : ICRAM.Mem),
      (step IC42P.P42 noOracle)^[T] ⟨IC42P.progA.size, u.R, u.N⟩ = ⟨IC42P.P42.length, u'.R, u'.N⟩ ∧
      T ≤ (G.arcs.length * 7 + 6) +
        (G.arcs.length * (G.arcs.length * (G.n * 28 + 40) + G.n * 22 + 82) + 2) +
        (G.arcs.length * 24 + 100) ∧
      ∀ O : Finset (Fin G.arcs.length), (∀ e, e ∈ O ↔ u'.N e.val ≠ 0) →
        IsIdentifying (G.toDigraph.Xflow s t) O ∧
        ∀ S' : Finset (Fin G.arcs.length), IsIdentifying (G.toDigraph.Xflow s t) S' →
          ∑ e ∈ O, w e ≤ ∑ e ∈ S', w e := by sorry

end IdentifyControl
