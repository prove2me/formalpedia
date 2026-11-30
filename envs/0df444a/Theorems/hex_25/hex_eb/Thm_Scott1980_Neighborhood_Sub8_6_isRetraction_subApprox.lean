-- Prove2me | Theorems.hex_25.hex_eb.Thm_Scott1980_Neighborhood_Sub8_6_isRetraction_subApprox
-- name    : Scott1980.Neighborhood.Sub8_6.isRetraction_subApprox
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:42:48.108145+00:00
-- url     : https://prove2.me/theorems/25eb2f15-bce2-5351-bbac-ebf20e22bda7
-- title:
--   Sub8 6: is Retraction sub Approx
-- statement:
--   **`subApprox` is a retraction**: `subApprox ∘ subApprox = subApprox`, from `subFilter`'s own
--   idempotency (`subFilter_subFilter`), itself inherited from `sub_sub`. Proved via `le_antisymm` on
--   `le_iff_toElementMap_le` (choice-free), rather than the classical `ext_of_toElementMap`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem86.lean#L367-L369
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem86.lean#L367-L369

import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_d3.hex_d2.Def_Scott1980_Neighborhood_Exercise213
import Definitions.hex_fa.hex_3f.Def_Scott1980_Neighborhood_Proposition611
import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}
open Scott1980.Neighborhood.Sub8_6

theorem Scott1980.Neighborhood.Sub8_6.isRetraction_subApprox : IsRetraction (subApprox (E := E)) := by sorry
