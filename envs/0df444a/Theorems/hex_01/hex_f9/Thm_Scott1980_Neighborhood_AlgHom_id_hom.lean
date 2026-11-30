-- Prove2me | Theorems.hex_01.hex_f9.Thm_Scott1980_Neighborhood_AlgHom_id_hom
-- name    : Scott1980.Neighborhood.AlgHom.id_hom
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:44:42.623132+00:00
-- url     : https://prove2.me/theorems/01f9fd7d-23a0-5ede-b231-4cf460706ca1
-- title:
--   Alg Hom: id hom
-- statement:
--   The Alg Hom construction uses the id hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition63.lean#L169-L169
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition63.lean#L169-L169

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_5c.hex_68.Def_Scott1980_Neighborhood_Definition63
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
universe u v w
variable {Obj : Type u} [Category Obj]
variable {T : Endofunctor Obj}
open Scott1980.Neighborhood.AlgHom

theorem Scott1980.Neighborhood.AlgHom.id_hom (A : TAlgebra T) : (AlgHom.id A).hom = Category.id A.carrier := by sorry

attribute [defeq] Scott1980.Neighborhood.AlgHom.id_hom
