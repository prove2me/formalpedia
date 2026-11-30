-- Prove2me | Theorems.hex_1f.hex_f3.Thm_NRR_Geometry_ConvexBody_ext_iff_mem
-- name    : NRR.Geometry.ConvexBody.ext_iff_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:54:16.703033+00:00
-- url     : https://prove2.me/theorems/1ff36e92-caff-5812-a61e-7a8ffc695ef8
-- title:
--   Convex Body: ext iff mem
-- statement:
--   Membership extensionality: two convex bodies are equal iff they have the same points.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Basic.lean#L101-L103
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Basic.lean#L101-L103

import Mathlib
import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
set_option autoImplicit true
open NRR NRR.Geometry
variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
open NRR.Geometry.ConvexBody

theorem NRR.Geometry.ConvexBody.ext_iff_mem {K L : ConvexBody E} :
    K = L ↔ ∀ x : E, x ∈ (K : Set E) ↔ x ∈ (L : Set E) := by sorry
