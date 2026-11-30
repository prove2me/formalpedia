-- Prove2me | Theorems.hex_39.hex_21.Thm_Scott1980_Neighborhood_subU_principal_eq_of_rel_self
-- name    : Scott1980.Neighborhood.subU_principal_eq_of_rel_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:58:14.080945+00:00
-- url     : https://prove2.me/theorems/3921d0b7-91d1-5227-9bd1-e8145378b240
-- title:
--   Neighborhood: sub U principal eq of rel self
-- statement:
--   **`subU`'s self-relating neighbourhoods are exactly fixed under `principal`.** If `subU.rel T T`,
--   the "witnessing element" `↑T` is *exactly* fixed by `subU` (not merely approximated): `≤` is
--   `subU`'s projection property (`subU ≤ I`), `≥` is `principal_le_of_mem` applied to the membership
--   `subU.rel T T` gives via `rel_iff_mem_principal`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L601-L605
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L601-L605

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.subU_principal_eq_of_rel_self {T : Set ℚ} (hT : U.mem T) (hTT : subU.rel T T) :
    subU.toElementMap (U.principal hT) = U.principal hT := by sorry
