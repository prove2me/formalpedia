-- Prove2me | Theorems.hex_28.hex_44.Thm_Scott1980_Neighborhood_eq_iSupDirected_scPrincipal
-- name    : Scott1980.Neighborhood.eq_iSupDirected_scPrincipal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:58:19.755326+00:00
-- url     : https://prove2.me/theorems/2844af40-7cda-5cc6-8773-9513bb65bc7c
-- title:
--   Neighborhood: eq i Sup Directed sc Principal
-- statement:
--   **`t` is the directed sup of its own self-consistent approximants.** Cofinality
--   (`exists_rel_self_subset_of_mem`) shows the self-consistent sub-family already has the same sup as
--   the full principal-approximant family (`eq_iSupDirected_principal`), namely `t` itself.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L641-L652
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L641-L652

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.eq_iSupDirected_scPrincipal {t : U.Element} (ht : subU.toElementMap t = t) :
    t = NeighborhoodSystem.iSupDirected scPrincipal (scFamily_directed ht) := by sorry
