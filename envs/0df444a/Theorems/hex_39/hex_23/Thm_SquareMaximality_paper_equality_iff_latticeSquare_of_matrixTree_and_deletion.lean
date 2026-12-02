-- Prove2me | Theorems.hex_39.hex_23.Thm_SquareMaximality_paper_equality_iff_latticeSquare_of_matrixTree_and_deletion
-- name    : SquareMaximality.paper_equality_iff_latticeSquare_of_matrixTree_and_deletion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T15:26:08.206249+00:00
-- url     : https://prove2.me/theorems/3923d891-39a5-5969-8169-88f7dbe770f2
-- title:
--   Square Maximality: paper equality iff lattice Square of matrix Tree and deletion
-- statement:
--   Modular equality theorem from explicit Matrix--Tree and planar deletion
--   inputs.  Both inputs are constructed later in this module.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Paper.lean#L49-L56
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Paper.lean#L49-L56

import Definitions.hex_60.hex_f0.Def_SquareMaximality_Staged
import Definitions.hex_23.hex_1b.Def_SquareMaximality_Subgraphs
import Definitions.hex_f9.hex_7b.Def_SquareMaximality_Boundary_MatrixTreeCompletion
import Definitions.hex_e1.hex_91.Def_SquareMaximality_Inputs_MatrixTreeBridge
import Definitions.hex_24.hex_5d.Def_SquareMaximality_Inputs_MatrixTreeTheorem
import Definitions.hex_4e.hex_1d.Def_SquareMaximality_Paper
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality

theorem SquareMaximality.paper_equality_iff_latticeSquare_of_matrixTree_and_deletion
    (hMatrixTree : LabeledMultigraphCofactorInput.{0, 0})
    (hDeletion : Boundary.CanonicalVacancyDeletionInput)
    {n : ℕ} (hn : 0 < n) (S : Finset Point) (hcard : S.card = n ^ 2) :
    tau S = tauRect n n ↔ IsLatticeSquare S n := by sorry
