-- Prove2me | Theorems.hex_03.hex_62.Thm_SquareMaximality_Dual_wordsPrefixGraph_succ_eq_seriesExtension
-- name    : SquareMaximality.Dual.wordsPrefixGraph_succ_eq_seriesExtension
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:18:40.444287+00:00
-- url     : https://prove2.me/theorems/036242a3-5d90-51bd-a677-c44bc1fa71f4
-- title:
--   Dual: words Prefix Graph succ eq series Extension
-- statement:
--   At a complete-square southeast step, the new prefix is exactly the old
--   prefix plus the two incident north/west edges.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappSeries.lean#L1108-L1218
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappSeries.lean#L1108-L1218

import Definitions.hex_c2.hex_17.Def_SquareMaximality_Dual_TappResistance
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators

theorem SquareMaximality.Dual.wordsPrefixGraph_succ_eq_seriesExtension
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (coord : V ↪ Boundary.LatticePoint) (k : ℕ)
    (hk : k < Fintype.card V) (z : Boundary.LatticePoint)
    (hLattice : G ≤ Boundary.faceLattice.comap coord)
    (hsquare : ContainsUnitSquare G coord z)
    (hcoord : coord ((wordsOnPageOrderIso coord).toEquiv ⟨k, hk⟩) =
      (z.1 + 1, z.2)) :
    wordsPrefixGraph G coord (k + 1) =
      seriesExtension (wordsPrefixGraph G coord k)
        ((wordsOnPageOrderIso coord).toEquiv ⟨k, hk⟩)
        (unitSquareSWVertex hsquare)
        (unitSquareNECornerVertex hsquare) := by sorry
