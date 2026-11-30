-- Prove2me | Theorems.hex_18.hex_f0.Thm_Scott1980_Neighborhood_Exercise221_juxtapose_cone
-- name    : Scott1980.Neighborhood.Exercise221.juxtapose_cone
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:34:22.088147+00:00
-- url     : https://prove2.me/theorems/18f0d74d-9cd4-5adb-ad38-7ddc3e09b929
-- title:
--   Exercise221: juxtapose cone
-- statement:
--   **Left-to-right bias / "`x` infinite ⟹ `xy = x`".** On a partial input `σ⊥ = ↑(σΣ*)` the
--   juxtaposition returns `σ⊥` itself, *independently of `y`*. Since an infinite (total) sequence is the
--   directed union of its finite approximants `σ⊥`, this says `xy = x` for total infinite `x`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise221.lean#L263-L274
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise221.lean#L263-L274

import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_c6.hex_c6.Def_Scott1980_Neighborhood_Exercise221
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise221
open Scott1980.Neighborhood NeighborhoodSystem ExampleB

theorem Scott1980.Neighborhood.Exercise221.juxtapose_cone (σ : Str) (y : C.Element) :
    juxtapose.toElementMap₂ (C.principal (memC_cone σ)) y = C.principal (memC_cone σ) := by sorry
