-- Prove2me | Theorems.hex_37.hex_ba.Thm_RSGPaper_QuarticSplitOutput_split_joint
-- name    : RSGPaper.QuarticSplitOutput.split_joint
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T18:22:41.718161+00:00
-- url     : https://prove2.me/theorems/37baa0e2-8f94-53e1-b9bb-13aa7197d611
-- title:
--   Separate machines for the graph and its certificate
-- statement:
--   A joint fourth-root-time reduction yields one machine producing just the graph and another producing the binary chart and automorphism generator list. Both preserve the fourth-root running-time exponent, and the graph retains the promises in Theorem 5.2.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07

set_option autoImplicit false

theorem RSGPaper.QuarticSplitOutput.split_joint :
RSGPaper.SubexpTransfer.JointFourthRootReduction →
  ∃ (C : ℕ) (M₁ : Turing.TM2ComputableAux Bool Bool) (M₂ : Turing.TM2ComputableAux Bool Bool) (reduce :
    RSGRecognition.Word → RSGRecognition.Word) (supply : RSGRecognition.Word → RSGRecognition.Word),
    ∀ (φ : RSGRecognition.Formula),
      let T : ℝ :=
        (2 : ℝ) ^ ((C : ℝ) * ((RSGPaper.formulaSize φ : ℝ) + 1) ^ (1 / 4 : ℝ)) * (((RSGRecognition.formulaWord φ).length : ℝ) + 1) ^ C;
      RSGPaper.RunsWithin id M₁ reduce (RSGRecognition.formulaWord φ) T ∧
        RSGPaper.RunsWithin id M₂ supply (RSGRecognition.formulaWord φ) T ∧
          ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj) (ch : RSGPaper.BinaryChart (Fin n)) (gens :
            List (Equiv.Perm (Fin n))),
            reduce (RSGRecognition.formulaWord φ) = RSGRecognition.graphWord G adj ∧
              supply (RSGRecognition.formulaWord φ) = RSGPaper.chartWord ch ++ RSGPaper.permsWord gens ∧
                (n : ℝ) ≤ (2 : ℝ) ^ ((C : ℝ) * ((RSGPaper.formulaSize φ : ℝ) + 1) ^ (1 / 4 : ℝ)) ∧
                  G.Connected ∧
                    RSGPaper.IsVertexTransitive G ∧
                      G.IsBipartite ∧
                        (RSGRecognition.IsRSG G ↔ RSGRecognition.Satisfiable φ) ∧
                          RSGPaper.NoNontrivialModule G ∧
                            IsPGroup 2 ↥(RSGRecognition.GraphAut G) ∧
                              Subgroup.upperCentralSeries (↥(RSGRecognition.GraphAut G)) 4 = ⊤ ∧
                                RSGPaper.HasSystem G RSGPaper.IndexKind.vertex ∧
                                  RSGPaper.HasSystem G RSGPaper.IndexKind.edge ∧
                                    (∀ g ∈ RSGRecognition.GraphAut G, RSGPaper.InChart ch g) ∧
                                      Subgroup.closure {g : Equiv.Perm (Fin n) | g ∈ gens} = RSGRecognition.GraphAut G := by sorry
