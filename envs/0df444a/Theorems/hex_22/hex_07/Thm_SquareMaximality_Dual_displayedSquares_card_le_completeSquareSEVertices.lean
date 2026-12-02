-- Prove2me | Theorems.hex_22.hex_07.Thm_SquareMaximality_Dual_displayedSquares_card_le_completeSquareSEVertices
-- name    : SquareMaximality.Dual.displayedSquares_card_le_completeSquareSEVertices
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:20:57.035485+00:00
-- url     : https://prove2.me/theorems/2207be57-abda-535f-a8da-418f7a76dcee
-- title:
--   Dual: displayed Squares card le complete Square SEVertices
-- statement:
--   The Dual construction uses the displayed Squares card le complete Square SEVertices property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappResistance.lean#L383-L405
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappResistance.lean#L383-L405

import Definitions.hex_f7.hex_78.Def_SquareMaximality_Dual_InteriorTapp
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_c2.hex_17.Def_SquareMaximality_Dual_TappResistance
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators

theorem SquareMaximality.Dual.displayedSquares_card_le_completeSquareSEVertices
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (coord : V ↪ Boundary.LatticePoint)
    (squares : Finset Boundary.LatticePoint)
    (hsquares : ∀ z ∈ squares, ContainsUnitSquare G coord z) :
    squares.card ≤ (completeSquareSEVertices G coord).card := by sorry
