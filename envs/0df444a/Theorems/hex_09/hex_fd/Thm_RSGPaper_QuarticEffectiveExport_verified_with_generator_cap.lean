-- Prove2me | Theorems.hex_09.hex_fd.Thm_RSGPaper_QuarticEffectiveExport_verified_with_generator_cap
-- name    : RSGPaper.QuarticEffectiveExport.verified_with_generator_cap
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T21:04:30.189238+00:00
-- url     : https://prove2.me/theorems/09fd26dc-f673-556b-9eb9-8575bbdda37e
-- title:
--   Automorphism generation with the shorter list
-- statement:
--   For the graph in the fourth-root reduction, translations on each side and a swap suffice for the auxiliary action. Together with the colored generators their numbered lifts generate the full graph automorphism group and their total count is at most the number of vertices. The graph and its binary chart retain the structural promises and satisfiability equivalence.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and its proof

import Definitions.hex_59.hex_25.Def_rsg_quartic_generator_cap
import Theorems.hex_8c.hex_75.Thm_RSGPaper_QuarticEffectiveExport_base_generates
import Theorems.hex_21.hex_42.Thm_RSGPaper_QuarticEffectiveGraph_shape
set_option autoImplicit false
set_option maxRecDepth 8000

theorem RSGPaper.QuarticEffectiveExport.verified_with_generator_cap :
∀ {side : ℕ} (clauses : List (RSGPaper.QuarticGuardTable.Clause side)) (labels fuel : RSGRecognition.Word),
  List.length labels = 2 ^ RSGPaper.QuarticGraphReduction.labelDimension side →
    ∀ (width : List.length fuel = RSGPaper.QuarticEffectiveExport.TableWidth side),
      0 < side →
        RSGPaper.QuarticCanonicalWitness.NonemptyClauses clauses →
          have G := RSGPaper.QuarticEffectiveExport.numbered clauses labels;
          have C := RSGPaper.QuarticEffectiveExport.numberedChart side;
          have gs := RSGPaper.QuarticEffectiveExport.numberedGeneratorsWithCap clauses fuel width;
          G.Connected ∧
            RSGPaper.IsVertexTransitive G ∧
              G.IsBipartite ∧
                RSGPaper.NoNontrivialModule G ∧
                  IsPGroup 2 ↥(RSGRecognition.GraphAut G) ∧
                    Subgroup.upperCentralSeries (↥(RSGRecognition.GraphAut G)) 4 = ⊤ ∧
                      RSGPaper.HasSystem G RSGPaper.IndexKind.vertex ∧
                        RSGPaper.HasSystem G RSGPaper.IndexKind.edge ∧
                          (∀ g ∈ RSGRecognition.GraphAut G, RSGPaper.InChart C g) ∧
                            Subgroup.closure
                                  {g : Equiv.Perm (Fin (RSGPaper.QuarticEffectiveExport.vertexCount side)) | g ∈ gs} =
                                RSGRecognition.GraphAut G ∧
                              (RSGRecognition.IsRSG G ↔
                                ∃ (w :
                                  RSGPaper.QuarticGraphSteps.Channel →
                                    RSGPaper.QuarticChannelLayout.Slot side → RSGPaper.QuarticGraphSteps.Bit),
                                  RSGPaper.QuarticSufficiency.Satisfies clauses w) ∧ gs.length ≤ RSGPaper.QuarticEffectiveExport.vertexCount side := by sorry
