-- Prove2me | Theorems.hex_0c.hex_61.Thm_NodeStableProj_Main_lemma_B_1_general_program
-- name    : NodeStableProj.Main.lemma_B_1_general_program
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T13:26:46.906705+00:00
-- url     : https://prove2.me/theorems/0c611267-7e1d-5383-a413-620f0bd02a44
-- title:
--   Lemma B.1 (program, general input) — Algorithm 5 in O(n + m log m) steps
-- statement:
--   There is an admissible program $P$ on the unit-cost randomized real RAM such that:
--
--   1. for every $n$, every graph $G$ on the vertex set $\{1,\dots,n\}$, all integers $0<D<\hat D$, every $\tilde\varepsilon>0$ and every encoding of $G$ (vertices and edges in any order and orientation), the law of the output of $P$ is that of the edge set returned by Algorithm 5 on $G$ for some choice of the fallback rule (a maximal $\hat D$-bounded subgraph);
--   2. there is a constant $C$ such that, for all such inputs with $n\ge2$ and $m\ge2$ edges, every run of $P$ halts within $C(n+m\log m)$ steps.
--
--   **Formalization Note.** The paper names no machine; the machine is the one defined in the mission's definitions. This is the third part of Lemma B.1 on its own.
-- source:
--   Lemma B.1 of "Node Differential Privacy via Node-Stable Graph Projections" (STOC 2027 submission 1257), p. 32, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1257.pdf

import Mathlib
import Definitions.hex_3d.hex_db.Def_NodeStableProj_Main_Projection
import Definitions.hex_a7.hex_25.Def_NodeStableProj_Main_FastForward
import Definitions.hex_7a.hex_e6.Def_NodeStableProj_Main_Machine

open MeasureTheory

namespace NodeStableProj.Main

theorem lemma_B_1_general_program :
    ∃ P : Program, Admissible P ∧
      (∀ (n : ℕ) (G : Graph) (D Dhat : ℕ) (εt : ℝ) (vs : List ℕ) (es : List (ℕ × ℕ)),
        G.V = Finset.Icc 1 n → 0 < D → D < Dhat → 0 < εt → IsEncoding G vs es →
        ∃ F : Graph → Graph, IsFallbackRule Dhat F ∧
          projectionProgramLaw P D Dhat εt vs es =
            (alg5Law D Dhat εt F G).map edgeOutput) ∧
      ∃ C : ℝ, ∀ (n : ℕ) (G : Graph) (D Dhat : ℕ) (εt : ℝ) (vs : List ℕ) (es : List (ℕ × ℕ)),
        G.V = Finset.Icc 1 n → 0 < D → D < Dhat → 0 < εt → IsEncoding G vs es →
        2 ≤ n → 2 ≤ G.E.card →
        HaltsWithin P (projectionInit D Dhat εt vs es)
          (C * (n + G.E.card * Real.log G.E.card)) := by sorry

end NodeStableProj.Main
