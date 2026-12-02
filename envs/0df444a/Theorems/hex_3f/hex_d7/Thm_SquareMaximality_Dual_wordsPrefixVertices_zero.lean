-- Prove2me | Theorems.hex_3f.hex_d7.Thm_SquareMaximality_Dual_wordsPrefixVertices_zero
-- name    : SquareMaximality.Dual.wordsPrefixVertices_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:11:10.161185+00:00
-- url     : https://prove2.me/theorems/3fd7ebda-44ed-58df-a39f-910bd859fab7
-- title:
--   Dual: words Prefix Vertices zero
-- statement:
--   The Dual construction uses the words Prefix Vertices zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappResistance.lean#L223-L228
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappResistance.lean#L223-L228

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

theorem SquareMaximality.Dual.wordsPrefixVertices_zero
    {V : Type*} [Fintype V] (coord : V ↪ Boundary.LatticePoint) :
    wordsPrefixVertices coord 0 = ∅ := by sorry
