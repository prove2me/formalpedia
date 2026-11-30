-- Prove2me | Theorems.hex_1b.hex_a2.Thm_P2M_Scott1980_Neighborhood_proj__comp_embedFst_e24f9600eb9f
-- name    : P2M_Scott1980_Neighborhood_proj__comp_embedFst_e24f9600eb9f
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:36:17.979982+00:00
-- url     : https://prove2.me/theorems/1ba21d38-e481-59e1-8d7e-d87944e319e8
-- title:
--   P2 M Scott1980 Neighborhood proj  comp embed Fst e24f9600eb9f: P2 M Scott1980 Neighborhood proj  comp embed Fst e24f9600eb9f
-- statement:
--   The P2 M Scott1980 Neighborhood proj  comp embed Fst e24f9600eb9f construction uses the P2 M Scott1980 Neighborhood proj  comp embed Fst e24f9600eb9f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise820.lean#L97-L100
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise820.lean#L97-L100

import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_6f.hex_07.Def_Scott1980_Neighborhood_Exercise820
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u v
variable {α : Type u} {β : Type v} (A : NeighborhoodSystem α) (B : NeighborhoodSystem β)

theorem P2M_Scott1980_Neighborhood_proj__comp_embedFst_e24f9600eb9f : (proj₀ A B).comp (embedFst A B) = idMap A := by sorry

alias «Scott1980».«Neighborhood».«proj₀_comp_embedFst» := P2M_Scott1980_Neighborhood_proj__comp_embedFst_e24f9600eb9f
