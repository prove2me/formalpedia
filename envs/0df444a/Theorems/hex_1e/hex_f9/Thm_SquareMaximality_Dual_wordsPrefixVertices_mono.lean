-- Prove2me | Theorems.hex_1e.hex_f9.Thm_SquareMaximality_Dual_wordsPrefixVertices_mono
-- name    : SquareMaximality.Dual.wordsPrefixVertices_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:11:37.9791+00:00
-- url     : https://prove2.me/theorems/1ef9448f-f62d-53ec-a255-b6e2f30d2e90
-- title:
--   Dual: words Prefix Vertices mono
-- statement:
--   The Dual construction uses the words Prefix Vertices mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappResistance.lean#L251-L259
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappResistance.lean#L251-L259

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

theorem SquareMaximality.Dual.wordsPrefixVertices_mono
    {V : Type*} [Fintype V] (coord : V ↪ Boundary.LatticePoint)
    {k l : ℕ} (hkl : k ≤ l) :
    wordsPrefixVertices coord k ⊆ wordsPrefixVertices coord l := by sorry
