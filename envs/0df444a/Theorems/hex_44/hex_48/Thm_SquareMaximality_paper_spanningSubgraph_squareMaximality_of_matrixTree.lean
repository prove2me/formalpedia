-- Prove2me | Theorems.hex_44.hex_48.Thm_SquareMaximality_paper_spanningSubgraph_squareMaximality_of_matrixTree
-- name    : SquareMaximality.paper_spanningSubgraph_squareMaximality_of_matrixTree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T15:25:47.615833+00:00
-- url     : https://prove2.me/theorems/4448b3c2-a7db-501c-9c3e-a2407b7da705
-- title:
--   Square Maximality: paper spanning Subgraph square Maximality of matrix Tree
-- statement:
--   The introductory formulation for an arbitrary spanning subgraph of the
--   square lattice. Adding all available lattice edges can only increase its
--   tree count.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Paper.lean#L94-L103
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Paper.lean#L94-L103

import Definitions.hex_60.hex_f0.Def_SquareMaximality_Staged
import Definitions.hex_23.hex_1b.Def_SquareMaximality_Subgraphs
import Definitions.hex_f9.hex_7b.Def_SquareMaximality_Boundary_MatrixTreeCompletion
import Definitions.hex_e1.hex_91.Def_SquareMaximality_Inputs_MatrixTreeBridge
import Definitions.hex_24.hex_5d.Def_SquareMaximality_Inputs_MatrixTreeTheorem
import Definitions.hex_4e.hex_1d.Def_SquareMaximality_Paper
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality

theorem SquareMaximality.paper_spanningSubgraph_squareMaximality_of_matrixTree
    (hMatrixTree : LabeledMultigraphCofactorInput.{0, 0})
    {n : ℕ} (hn : 0 < n) (S : Finset Point) (hcard : S.card = n ^ 2)
    (G : SimpleGraph {p : Point // p ∈ S}) (hG : G ≤ inducedGrid S) :
    treeCount G ≤ tauRect n n := by sorry
