-- Prove2me | Theorems.hex_0d.hex_27.Thm_Scott1980_Neighborhood_entails_iff_evalSet_subset
-- name    : Scott1980.Neighborhood.entails_iff_evalSet_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:43:54.287457+00:00
-- url     : https://prove2.me/theorems/0d27f400-e27a-5d2e-86c2-37f84624accd
-- title:
--   Neighborhood: entails iff eval Set subset
-- statement:
--   **The bijection is an order correspondence, not just a set bijection**: semantic entailment
--   matches `⊆` of the corresponding `evalSet`s, by the same finitary argument as
--   `semanticEquiv_iff_evalSet_eq`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise813b.lean#L235-L248
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise813b.lean#L235-L248

import Definitions.hex_3e.hex_30.Def_Scott1980_Neighborhood_Exercise813a
import Definitions.hex_b6.hex_c6.Def_Scott1980_Neighborhood_Exercise813b
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood

theorem Scott1980.Neighborhood.entails_iff_evalSet_subset {φ ψ : Formula} :
    Entails φ ψ ↔ evalSet φ ⊆ evalSet ψ := by sorry
