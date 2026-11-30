-- Prove2me | Theorems.hex_21.hex_42.Thm_RSGPaper_QuarticEffectiveGraph_shape
-- name    : RSGPaper.QuarticEffectiveGraph.shape
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T18:18:01.018819+00:00
-- url     : https://prove2.me/theorems/2142cd59-e862-5c21-8e9a-a986727f1bab
-- title:
--   Structural properties of the effective graph
-- statement:
--   For a label word of the required length, the effective graph is connected, bipartite, vertex transitive, and has no nontrivial modules. The theorem identifies its automorphism action and gives the compatibility criterion for systems in terms of the base palette.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07

set_option autoImplicit false

theorem RSGPaper.QuarticEffectiveGraph.shape :
∀ {side : ℕ} (fuel : RSGRecognition.Word) (clauses : List (RSGPaper.QuarticGuardTable.Clause side)),
  List.length fuel = 2 ^ RSGPaper.QuarticGraphReduction.labelDimension side →
    have G := RSGPaper.QuarticEffectiveGraph.graph fuel clauses;
    G.Connected ∧
      G.IsBipartite ∧
        RSGPaper.NoNontrivialModule G ∧
          (∃ (e :
              ↥(RSGPaper.ColorRemovalAction.colored (RSGPaper.QuarticEffectiveGraph.palette clauses)) ×
                  RSGPaper.ColorRemovalGroup.SideAction (RSGPaper.QuarticGraphReduction.labelDimension side) ≃*
                ↥(RSGRecognition.GraphAut G)),
              ∀
                (p :
                  ↥(RSGPaper.ColorRemovalAction.colored (RSGPaper.QuarticEffectiveGraph.palette clauses)) ×
                    RSGPaper.ColorRemovalGroup.SideAction (RSGPaper.QuarticGraphReduction.labelDimension side)),
                (e p).val = p.2.on p.1.val) ∧
            RSGPaper.IsVertexTransitive G ∧
              ∀ (k : RSGPaper.IndexKind),
                RSGPaper.HasSystem G k ↔
                  ∃ (σ :
                    RSGPaper.IdxType
                        (RSGPaper.ColorRemovalAutomorphisms.baseGraph
                          (RSGPaper.QuarticGraphReduction.basePalette clauses))
                        k →
                      ↥(RSGRecognition.GraphAut
                          (RSGPaper.ColorRemovalAutomorphisms.baseGraph
                            (RSGPaper.QuarticGraphReduction.basePalette clauses)))),
                    RSGPaper.IsSystem
                        (RSGPaper.ColorRemovalAutomorphisms.baseGraph
                          (RSGPaper.QuarticGraphReduction.basePalette clauses))
                        k σ ∧
                      ∀
                        (a :
                          RSGPaper.IdxType
                            (RSGPaper.ColorRemovalAutomorphisms.baseGraph
                              (RSGPaper.QuarticGraphReduction.basePalette clauses))
                            k),
                        ↑(σ a) ∈
                          RSGPaper.ColorRemovalAction.colored (RSGPaper.QuarticGraphReduction.basePalette clauses) := by sorry
