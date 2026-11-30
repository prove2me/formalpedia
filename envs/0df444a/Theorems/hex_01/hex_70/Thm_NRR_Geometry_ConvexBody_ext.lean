-- Prove2me | Theorems.hex_01.hex_70.Thm_NRR_Geometry_ConvexBody_ext
-- name    : NRR.Geometry.ConvexBody.ext
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T09:32:45.318545+00:00
-- url     : https://prove2.me/theorems/0170877e-73be-4b81-b521-806ecdaa3887
-- title:
--   Convex Body: ext
-- statement:
--   **Extensionality**: two convex bodies with equal carriers are equal. The remaining proof
--   fields are equal by proof irrelevance.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Basic.lean#L97-L98
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Basic.lean#L97-L98

import Mathlib
import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
set_option autoImplicit true
open NRR NRR.Geometry
variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
open NRR.Geometry.ConvexBody

theorem NRR.Geometry.ConvexBody.ext {K L : ConvexBody E} (h : (K : Set E) = (L : Set E)) : K = L := by sorry
