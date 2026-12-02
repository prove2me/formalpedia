-- Prove2me | Theorems.hex_42.hex_a1.Thm_SquareMaximality_equality_iff_latticeSquare
-- name    : SquareMaximality.equality_iff_latticeSquare
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T15:26:19.757032+00:00
-- url     : https://prove2.me/theorems/42a1f333-7f04-551c-a5e0-fd8b501b9b8a
-- title:
--   Square Maximality: equality iff lattice Square
-- statement:
--   Equality in square maximality holds exactly for a translate of the
--   standard `n × n` lattice square.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Theorem.lean#L34-L37
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Theorem.lean#L34-L37

import Definitions.hex_4e.hex_1d.Def_SquareMaximality_Paper
import Definitions.hex_bd.hex_cd.Def_SquareMaximality_Theorem
import Theorems.hex_8c.hex_4e.Thm_SquareMaximality_PaperStagedInputs_equality_iff_latticeSquare
import Theorems.hex_f6.hex_5a.Thm_SquareMaximality_StagedEqualityInputs_equality_iff_latticeSquare

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
universe uV uE

theorem SquareMaximality.equality_iff_latticeSquare
    {n : ℕ} (hn : 0 < n) (S : Finset Point) (hcard : S.card = n ^ 2) :
    tau S = tauRect n n ↔ IsLatticeSquare S n := by sorry
