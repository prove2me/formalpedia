-- Prove2me | Theorems.hex_02.hex_ad.Thm_SquareMaximality_paper_spanningSubgraph_equality_iff
-- name    : SquareMaximality.paper_spanningSubgraph_equality_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T15:26:19.685405+00:00
-- url     : https://prove2.me/theorems/02adbbd7-4449-53ef-9ffb-d69328a6b356
-- title:
--   Square Maximality: paper spanning Subgraph equality iff
-- statement:
--   Equality for an arbitrary square-lattice spanning subgraph, with
--   Matrix--Tree discharged internally.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Paper.lean#L193-L199
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Paper.lean#L193-L199

import Definitions.hex_60.hex_f0.Def_SquareMaximality_Staged
import Definitions.hex_23.hex_1b.Def_SquareMaximality_Subgraphs
import Definitions.hex_f9.hex_7b.Def_SquareMaximality_Boundary_MatrixTreeCompletion
import Definitions.hex_e1.hex_91.Def_SquareMaximality_Inputs_MatrixTreeBridge
import Definitions.hex_24.hex_5d.Def_SquareMaximality_Inputs_MatrixTreeTheorem
import Definitions.hex_4e.hex_1d.Def_SquareMaximality_Paper
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality

theorem SquareMaximality.paper_spanningSubgraph_equality_iff
    {n : ℕ} (hn : 0 < n) (S : Finset Point) (hcard : S.card = n ^ 2)
    (G : SimpleGraph {p : Point // p ∈ S}) (hG : G ≤ inducedGrid S) :
    treeCount G = tauRect n n ↔
      G = inducedGrid S ∧ IsLatticeSquare S n := by sorry
