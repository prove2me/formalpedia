-- Prove2me | Theorems.hex_0d.hex_0e.Thm_Scott1980_Neighborhood_isoInj_isComputableMap
-- name    : Scott1980.Neighborhood.isoInj_isComputableMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:24:28.454708+00:00
-- url     : https://prove2.me/theorems/0d0e0d2f-e3d3-41b8-b3d7-c22abc9eefba
-- title:
--   Neighborhood: iso Inj is Computable Map
-- statement:
--   **`isoInj` is computable** relative to `P`/`DprimeUCodePresentation P`: its raw-index relation is
--   `incl_computable` reindexed by the primitive-recursive `eIdx P` in the second argument.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88n.lean#L124-L132
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88n.lean#L124-L132

import Definitions.hex_1d.hex_26.Def_Scott1980_Neighborhood_Theorem88f
import Definitions.hex_ed.hex_fd.Def_Scott1980_Neighborhood_Theorem88n
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.isoInj_isComputableMap : IsComputableMap P (DprimeUCodePresentation P) (isoInj P) := by sorry
