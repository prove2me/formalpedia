-- Prove2me | Theorems.hex_36.hex_4a.Thm_SquareMaximality_Boundary_interiorComponents_pairwiseDisjoint
-- name    : SquareMaximality.Boundary.interiorComponents_pairwiseDisjoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:23:51.827023+00:00
-- url     : https://prove2.me/theorems/364a13ea-1eb7-5d48-b9dc-c3bb33f5ecbd
-- title:
--   Boundary: interior Components pairwise Disjoint
-- statement:
--   The Boundary construction uses the interior Components pairwise Disjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Components.lean#L75-L86
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Components.lean#L75-L86

import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King
import Definitions.hex_b5.hex_1f.Def_SquareMaximality_Boundary_Components
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open SimpleGraph

theorem SquareMaximality.Boundary.interiorComponents_pairwiseDisjoint (R S : ℕ) (V : Finset LatticePoint) :
    Pairwise fun c d : InteriorComponentIndex R S V =>
      Disjoint (interiorComponent R S V c) (interiorComponent R S V d) := by sorry
