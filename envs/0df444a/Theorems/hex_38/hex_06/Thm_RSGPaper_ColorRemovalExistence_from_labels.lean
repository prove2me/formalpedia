-- Prove2me | Theorems.hex_38.hex_06.Thm_RSGPaper_ColorRemovalExistence_from_labels
-- name    : RSGPaper.ColorRemovalExistence.from_labels
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T18:11:58.487887+00:00
-- url     : https://prove2.me/theorems/3806b723-fb3f-5967-bac9-bddcc896c4fe
-- title:
--   Properties of a color-removal graph with given labels
-- statement:
--   For fixed label sets satisfying the cardinality and rigidity hypotheses, the color-removal graph is connected, inherits the bipartite and module promises, and admits the stated product action and system equivalences.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07

set_option autoImplicit false

theorem RSGPaper.ColorRemovalExistence.from_labels :
∀ {U : Type} [inst : Fintype U] {c : ℕ} (B : RSGPaper.ColorRemovalGraph.Palette U c) {t : ℕ}
  (S : Fin c → Finset (RSGPaper.Pos t)) (M : ℕ),
  0 < t →
    2 * Fintype.card U * M < Fintype.card (RSGPaper.Pos t) →
      (∀ (i : Fin c), 0 ∈ S i) →
        (∀ (i : Fin c), (S i).card ≤ M) →
          (Function.Injective fun (i : Fin c) => (S i).card) →
            (∀ (i : Fin c), RSGPaper.ColorRemovalRigidity.IsolatedDirections (S i)) →
              (∀ (i : Fin c) (a : RSGPaper.Pos t), (∀ (x : RSGPaper.Pos t), x + a ∈ S i ↔ x ∈ S i) → a = 0) →
                (RSGPaper.ColorRemovalAutomorphisms.baseGraph B).Connected →
                  (∀ (u : U), ∃ (v : U), (RSGPaper.ColorRemovalAutomorphisms.baseGraph B).Adj u v) →
                    (RSGPaper.ColorRemovalGraph.graph B S).Connected ∧
                      ((RSGPaper.ColorRemovalAutomorphisms.baseGraph B).IsBipartite →
                          (RSGPaper.ColorRemovalGraph.graph B S).IsBipartite ∧
                            RSGPaper.NoNontrivialModule (RSGPaper.ColorRemovalGraph.graph B S)) ∧
                        (∃ (e :
                            ↥(RSGPaper.ColorRemovalAction.colored B) × RSGPaper.ColorRemovalGroup.SideAction t ≃*
                              ↥(RSGRecognition.GraphAut (RSGPaper.ColorRemovalGraph.graph B S))),
                            ∀ (p : ↥(RSGPaper.ColorRemovalAction.colored B) × RSGPaper.ColorRemovalGroup.SideAction t),
                              (e p).val = p.2.on p.1.val) ∧
                          ((∀ (u v : U), ∃ (π : ↥(RSGPaper.ColorRemovalAction.colored B)), π.val u = v) →
                              RSGPaper.IsVertexTransitive (RSGPaper.ColorRemovalGraph.graph B S)) ∧
                            ∀ (k : RSGPaper.IndexKind),
                              RSGPaper.HasSystem (RSGPaper.ColorRemovalGraph.graph B S) k ↔
                                ∃ (σ :
                                  RSGPaper.IdxType (RSGPaper.ColorRemovalAutomorphisms.baseGraph B) k →
                                    ↥(RSGRecognition.GraphAut (RSGPaper.ColorRemovalAutomorphisms.baseGraph B))),
                                  RSGPaper.IsSystem (RSGPaper.ColorRemovalAutomorphisms.baseGraph B) k σ ∧
                                    ∀ (a : RSGPaper.IdxType (RSGPaper.ColorRemovalAutomorphisms.baseGraph B) k),
                                      ↑(σ a) ∈ RSGPaper.ColorRemovalAction.colored B := by sorry
