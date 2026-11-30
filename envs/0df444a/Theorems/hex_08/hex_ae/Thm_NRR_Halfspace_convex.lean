-- Prove2me | Theorems.hex_08.hex_ae.Thm_NRR_Halfspace_convex
-- name    : NRR.Halfspace.convex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:59:21.280906+00:00
-- url     : https://prove2.me/theorems/08ae5cda-8c44-53a2-97c2-e1f776479bd2
-- title:
--   Halfspace: convex
-- statement:
--   A half‑space is convex.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/HalfSpace.lean#L27-L28
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/HalfSpace.lean#L27-L28

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_43.hex_f6.Def_NRR_Geometry_ConvexBody_HalfspaceCut
import Definitions.hex_0e.hex_69.Def_NRR_HalfSpace
import Theorems.hex_ad.hex_e6.Thm_NRR_Geometry_ConvexBody_convex

set_option autoImplicit true
open NRR
open scoped RealInnerProductSpace
open NRR NRR.Halfspace

theorem NRR.Halfspace.convex (u : E2) (c : ℝ) : Convex ℝ (Halfspace.of u c) := by sorry
