-- Prove2me | Theorems.hex_35.hex_f5.Thm_SquareMaximality_Dual_wordsPrefixMultiplier_eq_two_add_twoForestResistance
-- name    : SquareMaximality.Dual.wordsPrefixMultiplier_eq_two_add_twoForestResistance
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:18:46.309766+00:00
-- url     : https://prove2.me/theorems/35f53a63-2e67-5aa5-8100-05494f099f07
-- title:
--   Dual: words Prefix Multiplier eq two add two Forest Resistance
-- statement:
--   The prefix multiplier at a complete southeast square step is exactly
--   `2 +` the genuine old-prefix two-forest resistance.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappSeries.lean#L1291-L1308
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappSeries.lean#L1291-L1308

import Definitions.hex_c2.hex_17.Def_SquareMaximality_Dual_TappResistance
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators

theorem SquareMaximality.Dual.wordsPrefixMultiplier_eq_two_add_twoForestResistance
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (coord : V ↪ Boundary.LatticePoint) (k : ℕ)
    (hk : k < Fintype.card V) (z : Boundary.LatticePoint)
    (hLattice : G ≤ Boundary.faceLattice.comap coord)
    (hsquare : ContainsUnitSquare G coord z)
    (hcoord : coord ((wordsOnPageOrderIso coord).toEquiv ⟨k, hk⟩) =
      (z.1 + 1, z.2)) :
    wordsPrefixMultiplier G coord k =
      2 + twoForestResistance (wordsPrefixGraph G coord k)
        (unitSquareSWVertex hsquare) (unitSquareNECornerVertex hsquare) := by sorry
