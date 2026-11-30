-- Prove2me | Theorems.hex_06.hex_96.Thm_NRR_Halfspace_isClosed
-- name    : NRR.Halfspace.isClosed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:04:31.987055+00:00
-- url     : https://prove2.me/theorems/0696fc5f-66d0-4253-ad42-d7021d548c62
-- title:
--   Halfspace: is Closed
-- statement:
--   A half‑space is closed.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/HalfSpace.lean#L31-L32
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/HalfSpace.lean#L31-L32

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_43.hex_f6.Def_NRR_Geometry_ConvexBody_HalfspaceCut
import Definitions.hex_0e.hex_69.Def_NRR_HalfSpace
import Theorems.hex_aa.hex_b6.Thm_NRR_Geometry_ConvexBody_isClosed

set_option autoImplicit true
open NRR
open scoped RealInnerProductSpace
open NRR NRR.Halfspace

theorem NRR.Halfspace.isClosed (u : E2) (c : ℝ) : IsClosed (Halfspace.of u c) := by sorry
