-- Prove2me | Theorems.hex_0a.hex_b9.Thm_P2M_Scott1980_Neighborhood_proj__comp_diag_6278539a2b3d
-- name    : P2M_Scott1980_Neighborhood_proj__comp_diag_6278539a2b3d
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:55:22.360374+00:00
-- url     : https://prove2.me/theorems/0ab9c213-8a2a-4d79-b1fb-f01e180ea5b8
-- title:
--   P2 M Scott1980 Neighborhood proj  comp diag 6278539a2b3d: P2 M Scott1980 Neighborhood proj  comp diag 6278539a2b3d
-- statement:
--   The P2 M Scott1980 Neighborhood proj  comp diag 6278539a2b3d construction uses the P2 M Scott1980 Neighborhood proj  comp diag 6278539a2b3d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise314.lean#L58-L59
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise314.lean#L58-L59

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_7b.hex_f9.Def_Scott1980_Neighborhood_Exercise314
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} (V : NeighborhoodSystem α)

theorem P2M_Scott1980_Neighborhood_proj__comp_diag_6278539a2b3d : (proj₁ V V).comp (diag V) = idMap V := by sorry

alias «Scott1980».«Neighborhood».«proj₁_comp_diag» := P2M_Scott1980_Neighborhood_proj__comp_diag_6278539a2b3d
