-- Prove2me | Theorems.hex_25.hex_65.Thm_SquareMaximality_Dual_wordsPrefixGraph_square_neighbors_reachable
-- name    : SquareMaximality.Dual.wordsPrefixGraph_square_neighbors_reachable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:18:41.582179+00:00
-- url     : https://prove2.me/theorems/2565e467-6367-55d0-a95f-1cd1ae5ef98f
-- title:
--   Dual: words Prefix Graph square neighbors reachable
-- statement:
--   The Dual construction uses the words Prefix Graph square neighbors reachable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappSeries.lean#L1238-L1257
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappSeries.lean#L1238-L1257

import Definitions.hex_c2.hex_17.Def_SquareMaximality_Dual_TappResistance
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators

theorem SquareMaximality.Dual.wordsPrefixGraph_square_neighbors_reachable
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (coord : V ↪ Boundary.LatticePoint) (k : ℕ)
    (hk : k < Fintype.card V) (z : Boundary.LatticePoint)
    (hsquare : ContainsUnitSquare G coord z)
    (hcoord : coord ((wordsOnPageOrderIso coord).toEquiv ⟨k, hk⟩) =
      (z.1 + 1, z.2)) :
    (wordsPrefixGraph G coord k).Reachable
      (unitSquareSWVertex hsquare) (unitSquareNECornerVertex hsquare) := by sorry
