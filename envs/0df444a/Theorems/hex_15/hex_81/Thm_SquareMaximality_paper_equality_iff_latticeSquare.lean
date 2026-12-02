-- Prove2me | Theorems.hex_15.hex_81.Thm_SquareMaximality_paper_equality_iff_latticeSquare
-- name    : SquareMaximality.paper_equality_iff_latticeSquare
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T15:26:08.410922+00:00
-- url     : https://prove2.me/theorems/1581d003-d657-58dd-b646-c4c7aa8a9776
-- title:
--   Square Maximality: paper equality iff lattice Square
-- statement:
--   Equality holds exactly for translated axis-aligned lattice squares,
--   with no manuscript-specific or external mathematical hypotheses.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Paper.lean#L166-L170
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Paper.lean#L166-L170

import Definitions.hex_60.hex_f0.Def_SquareMaximality_Staged
import Definitions.hex_23.hex_1b.Def_SquareMaximality_Subgraphs
import Definitions.hex_f9.hex_7b.Def_SquareMaximality_Boundary_MatrixTreeCompletion
import Definitions.hex_e1.hex_91.Def_SquareMaximality_Inputs_MatrixTreeBridge
import Definitions.hex_24.hex_5d.Def_SquareMaximality_Inputs_MatrixTreeTheorem
import Definitions.hex_4e.hex_1d.Def_SquareMaximality_Paper
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality

theorem SquareMaximality.paper_equality_iff_latticeSquare
    {n : ℕ} (hn : 0 < n) (S : Finset Point) (hcard : S.card = n ^ 2) :
    tau S = tauRect n n ↔ IsLatticeSquare S n := by sorry
