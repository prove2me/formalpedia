-- Prove2me | Theorems.hex_0f.hex_5d.Thm_P2M_Scott1980_Neighborhood_embedFst_comp_proj__le_5fdec661e22c
-- name    : P2M_Scott1980_Neighborhood_embedFst_comp_proj__le_5fdec661e22c
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:36:21.252159+00:00
-- url     : https://prove2.me/theorems/0f5d30cf-42e2-5590-b0b9-4a1ae306675c
-- title:
--   P2 M Scott1980 Neighborhood embed Fst comp proj  le 5fdec661e22c: P2 M Scott1980 Neighborhood embed Fst comp proj  le 5fdec661e22c
-- statement:
--   The P2 M Scott1980 Neighborhood embed Fst comp proj  le 5fdec661e22c construction uses the P2 M Scott1980 Neighborhood embed Fst comp proj  le 5fdec661e22c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise820.lean#L102-L109
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise820.lean#L102-L109

import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_6f.hex_07.Def_Scott1980_Neighborhood_Exercise820
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u v
variable {α : Type u} {β : Type v} (A : NeighborhoodSystem α) (B : NeighborhoodSystem β)

theorem P2M_Scott1980_Neighborhood_embedFst_comp_proj__le_5fdec661e22c : (embedFst A B).comp (proj₀ A B) ≤ idMap (prod A B) := by sorry

alias «Scott1980».«Neighborhood».«embedFst_comp_proj₀_le» := P2M_Scott1980_Neighborhood_embedFst_comp_proj__le_5fdec661e22c
