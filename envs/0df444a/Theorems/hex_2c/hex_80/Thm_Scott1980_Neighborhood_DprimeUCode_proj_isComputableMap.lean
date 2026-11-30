-- Prove2me | Theorems.hex_2c.hex_80.Thm_Scott1980_Neighborhood_DprimeUCode_proj_isComputableMap
-- name    : Scott1980.Neighborhood.DprimeUCode_proj_isComputableMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:21:22.445146+00:00
-- url     : https://prove2.me/theorems/2c80e72f-4b64-5991-b5a7-041fad3beb42
-- title:
--   Neighborhood: Dprime UCode proj is Computable Map
-- statement:
--   **The projection `j : U → D''` is computable.** `j`'s relation `UX m \, j \, Yc P n` reduces to
--   the raw code-level subset test `UX m ⊆ UX (YseqCode P n)`, decidable by reindexing
--   `UComputablePresentation.incl_computable` along `YseqCode P` in the second argument.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88f.lean#L67-L80
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88f.lean#L67-L80

import Definitions.hex_e0.hex_36.Def_Scott1980_Neighborhood_Theorem88e
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_82.hex_d6.Def_Scott1980_Neighborhood_Proposition612
import Definitions.hex_1d.hex_26.Def_Scott1980_Neighborhood_Theorem88f
import Theorems.hex_81.hex_58.Thm_Domain_Recursive_REPred_proj

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.DprimeUCode_proj_isComputableMap :
    IsComputableMap UComputablePresentation (DprimeUCodePresentation P)
      (DprimeUCode_subsystem P).proj := by sorry
