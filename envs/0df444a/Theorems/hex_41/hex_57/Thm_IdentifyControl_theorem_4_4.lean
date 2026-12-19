-- Prove2me | Theorems.hex_41.hex_57.Thm_IdentifyControl_theorem_4_4
-- name    : IdentifyControl.theorem_4_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:57:37.905001+00:00
-- url     : https://prove2.me/theorems/41570467-796c-5911-996b-e0e3319feb23
-- title:
--   Theorem 4.4 — under UGC and P ≠ NP no $(2-\varepsilon)$-approximation for $s$-$t$-paths in DAGs
-- statement:
--   Assume the Unique Games Conjecture and $\mathrm P\neq\mathrm{NP}$. Then for no $\varepsilon>0$ is there a polynomial-time algorithm that, given a DAG $G=(V,E)$ and $s,t\in V$, always returns an identifying set for $X^{\mathrm{path}}_{G,s,t}$ of size at most $(2-\varepsilon)$ times the minimum size.
--
--   Differences from the source:
--   - encoding: an α-approximation algorithm (polynomial time, feasible output of size at most α·OPT) → a Turing machine of the published CookPvsNP model (polynomial-time computable map or language in P) on binary instance codes over Fin 3 (IdentifyControl.Encoding); reason: the standard model for discrete inputs; the codes are polynomially equivalent to adjacency-list codes
--   - encoding: a digraph G = (V, E) → finite types V, E with tail and head maps (parallel arcs, antiparallel arcs and loops allowed); paths are simple and identified with their arc sets; reason: the paper's proofs use parallel arcs (Theorem 4.10) and simple paths; same instances
--   - encoding: the unique games conjecture → IdentifyControl.UGC: for all η, γ > 0 some alphabet size N makes the (1 − η, γ)-gap Unique Games problem NP-hard under polynomial-time reductions (CookPvsNP model); reason: Khot's conjecture in the form used by Khot–Regev 2008, which the proof cites
-- source:
--   Klimm and Matuschke, When to Identify Is to Control: On the Controllability of Combinatorial Optimization Problems, arXiv:2602.16311v1, Theorem 4.4, p. 11 (PDF 12)

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding
import Definitions.hex_6b.hex_3f.Def_IdentifyControl_Complexity

set_option autoImplicit false

namespace IdentifyControl

/-- **Theorem 4.4** (Klimm and Matuschke, arXiv:2602.16311v1, Theorem 4.4, p. 11 (PDF 12)). Assuming
the unique games conjecture and `P ≠ NP`, the following problem does not have a
`(2 − ε)`-approximation for any `ε > 0`: given a DAG `G = (V, E)` and two vertices `s, t ∈ V`, find a
minimum-size identifying set for `X^path_{G,s,t}`.

**Formalization Note** `UGC` and `PneNP` are stated on the `CookPvsNP` model
(`Def_IdentifyControl_Complexity`). A `(2 − ε)`-approximation would be a polynomial-time computable
map from codes of `(G, s, t)` to arc-set codes whose output on every DAG instance is an identifying
set of size at most `(2 − ε)` times the size of every identifying set; for every `ε > 0` no such map
exists. -/
theorem theorem_4_4 (hUGC : UGC) (hPNP : PneNP) :
    ∀ ε : ℝ, 0 < ε → ¬ ∃ A : List Sym → List Sym, CookPvsNP.PolyTimeComputable A ∧
      ∀ I : STInst, I.G.toDigraph.IsDAG →
        ∃ S : Finset (Fin I.G.arcs.length), A I.enc = encSet S ∧
          IsIdentifying (I.G.toDigraph.Xpath I.s I.t) S ∧
          ∀ S' : Finset (Fin I.G.arcs.length), IsIdentifying (I.G.toDigraph.Xpath I.s I.t) S' →
            (S.card : ℝ) ≤ (2 - ε) * S'.card := by sorry

end IdentifyControl
