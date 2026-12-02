-- Prove2me | Theorems.hex_0c.hex_e6.Thm_SquareMaximality_paper_spanningSubgraph_lt_square
-- name    : SquareMaximality.paper_spanningSubgraph_lt_square
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T15:25:42.02055+00:00
-- url     : https://prove2.me/theorems/0ce63e85-60da-5e99-a951-ed97455b19ae
-- title:
--   Square Maximality: paper spanning Subgraph lt square
-- statement:
--   A proper connected spanning subgraph is strictly below the square, with
--   Matrix--Tree discharged internally.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Paper.lean#L183-L189
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Paper.lean#L183-L189

import Definitions.hex_60.hex_f0.Def_SquareMaximality_Staged
import Definitions.hex_23.hex_1b.Def_SquareMaximality_Subgraphs
import Definitions.hex_f9.hex_7b.Def_SquareMaximality_Boundary_MatrixTreeCompletion
import Definitions.hex_e1.hex_91.Def_SquareMaximality_Inputs_MatrixTreeBridge
import Definitions.hex_24.hex_5d.Def_SquareMaximality_Inputs_MatrixTreeTheorem
import Definitions.hex_4e.hex_1d.Def_SquareMaximality_Paper
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality

theorem SquareMaximality.paper_spanningSubgraph_lt_square
    {n : ℕ} (hn : 0 < n) (S : Finset Point) (hcard : S.card = n ^ 2)
    (G : SimpleGraph {p : Point // p ∈ S}) (hconn : G.Connected)
    (hproper : G < inducedGrid S) :
    treeCount G < tauRect n n := by sorry
