-- Prove2me | Theorems.hex_0f.hex_e5.Thm_IdentifyControl_corollary_4_2
-- name    : IdentifyControl.corollary_4_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:59:25.801274+00:00
-- url     : https://prove2.me/theorems/0fe52341-ec60-55f4-8da0-84bc736912e5
-- title:
--   Corollary 4.2 — polynomial-time minimum-weight identifying set for unit $s$-$t$-flows
-- statement:
--   There is an algorithm that, given a digraph $G=(V,E)$, nodes $s,t\in V$ and weights $w\in\mathbb R^E$, finds in polynomial time an identifying set $S$ for $X^{\mathrm{flow}}_{G,s,t}$ minimizing $\sum_{e\in S}w_e$.
--
--   Formally: one real-RAM program and one exponent $c$ such that on every instance ($V=\{0,\dots,n-1\}$, $E=\{0,\dots,m-1\}$, arbitrary real $w$) the program halts within $(n+m)^c+c$ steps and outputs an identifying set of minimum weight.
--
--   Differences from the source:
--   - encoding: an algorithm running in (oracle-)polynomial time on real input → one program of the deterministic unit-cost real RAM (IdentifyControl.RealRAM; integer constants, exact field operations and comparisons on reals, index arithmetic without multiplication, unit-cost oracle calls) with input layout graphInput, halting within (|V| + |E|)^c + c steps on every input; reason: real data have no finite binary code; the real RAM is the standard model for strongly (oracle-)polynomial algorithms and allows no floor or packing tricks
--   - encoding: a digraph G = (V, E) → finite types V, E with tail and head maps (parallel arcs, antiparallel arcs and loops allowed); paths are simple and identified with their arc sets; reason: the paper's proofs use parallel arcs (Theorem 4.10) and simple paths; same instances
--   - reading: X^flow_{G,s,t}, the s-t-flows of value 1 with balance b_v = −1 at s, 1 at t (s = t not excluded) → the balance vector is b = χ_t − χ_s, which for s = t is 0, so X^flow is then the set of nonnegative circulations; reason: the printed balance formula is contradictory at s = t; this reading keeps the statement true there (the paper's proof applies verbatim) and agrees with the source for every s ≠ t
-- source:
--   Klimm and Matuschke, When to Identify Is to Control: On the Controllability of Combinatorial Optimization Problems, arXiv:2602.16311v1, Corollary 4.2, p. 10 (PDF 11)

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding
import Definitions.hex_8e.hex_d5.Def_IdentifyControl_RealRAM
import Definitions.hex_03.hex_f8.Def_IdentifyControl_RAMInputs

set_option autoImplicit false

namespace IdentifyControl

/-- **Corollary 4.2** (Klimm and Matuschke, arXiv:2602.16311v1, Corollary 4.2, p. 10 (PDF 11)).
There is an algorithm that, given a digraph `G = (V, E)`, two nodes `s, t ∈ V` and weights
`w ∈ ℝ^E`, finds an identifying set `S` of `X^flow_{G,s,t}` minimizing `∑_{e ∈ S} w_e` in
polynomial time.

**Formalization Note** A real-RAM program (`Def_IdentifyControl_RealRAM`) with input layout
`graphInput` (nodes `Fin n`, arcs `Fin m`); polynomial time is `(n + m)^c + c` steps for one
constant `c`. Weights are arbitrary reals (negative weights allowed). -/
theorem corollary_4_2 :
    ∃ (P : Program) (c : ℕ), ∀ (G : DigraphInst) (s t : Fin G.n) (w : Fin G.arcs.length → ℝ),
      HaltsWithin P noOracle (graphInput G s t w).1 (graphInput G s t w).2
          ((G.n + G.arcs.length) ^ c + c) ∧
      IsIdentifying (G.toDigraph.Xflow s t)
          (outputSet P noOracle (graphInput G s t w).1 (graphInput G s t w).2
            ((G.n + G.arcs.length) ^ c + c) G.arcs.length) ∧
      ∀ S' : Finset (Fin G.arcs.length), IsIdentifying (G.toDigraph.Xflow s t) S' →
        ∑ e ∈ outputSet P noOracle (graphInput G s t w).1 (graphInput G s t w).2
            ((G.n + G.arcs.length) ^ c + c) G.arcs.length, w e ≤ ∑ e ∈ S', w e := by sorry

end IdentifyControl
