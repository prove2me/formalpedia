-- Prove2me | Theorems.hex_12.hex_43.Thm_P2M_Scott1980_Neighborhood_proj__comp_diag_3af42e54d98c
-- name    : P2M_Scott1980_Neighborhood_proj__comp_diag_3af42e54d98c
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:54:46.618624+00:00
-- url     : https://prove2.me/theorems/1243cc06-f771-5774-b446-e14141b73b8d
-- title:
--   P2 M Scott1980 Neighborhood proj  comp diag 3af42e54d98c: P2 M Scott1980 Neighborhood proj  comp diag 3af42e54d98c
-- statement:
--   **Exercise 3.14 (Scott 1981, PRG-19).** Post-composing the diagonal with the two projections
--   returns the identity: `p₀ ∘ diag = I` and `p₁ ∘ diag = I`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise314.lean#L55-L56
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise314.lean#L55-L56

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_7b.hex_f9.Def_Scott1980_Neighborhood_Exercise314
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} (V : NeighborhoodSystem α)

theorem P2M_Scott1980_Neighborhood_proj__comp_diag_3af42e54d98c : (proj₀ V V).comp (diag V) = idMap V := by sorry

alias «Scott1980».«Neighborhood».«proj₀_comp_diag» := P2M_Scott1980_Neighborhood_proj__comp_diag_3af42e54d98c
