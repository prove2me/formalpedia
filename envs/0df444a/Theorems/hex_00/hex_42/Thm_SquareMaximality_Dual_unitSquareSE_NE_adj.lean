-- Prove2me | Theorems.hex_00.hex_42.Thm_SquareMaximality_Dual_unitSquareSE_NE_adj
-- name    : SquareMaximality.Dual.unitSquareSE_NE_adj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:18:23.825158+00:00
-- url     : https://prove2.me/theorems/00424f5c-b02d-5323-8828-7a117f210aa9
-- title:
--   Dual: unit Square SE NE adj
-- statement:
--   The Dual construction uses the unit Square SE NE adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappSeries.lean#L920-L933
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappSeries.lean#L920-L933

import Definitions.hex_c2.hex_17.Def_SquareMaximality_Dual_TappResistance
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators

theorem SquareMaximality.Dual.unitSquareSE_NE_adj
    {V : Type*} {G : SimpleGraph V}
    {coord : V ↪ Boundary.LatticePoint} {z : Boundary.LatticePoint}
    (h : ContainsUnitSquare G coord z) :
    G.Adj (unitSquareSEVertex h) (unitSquareNECornerVertex h) := by sorry
