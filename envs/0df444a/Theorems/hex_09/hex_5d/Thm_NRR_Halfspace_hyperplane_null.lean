-- Prove2me | Theorems.hex_09.hex_5d.Thm_NRR_Halfspace_hyperplane_null
-- name    : NRR.Halfspace.hyperplane_null
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:59:14.280105+00:00
-- url     : https://prove2.me/theorems/095d411f-3c36-59f2-91b0-27e5e549c34a
-- title:
--   Halfspace: hyperplane null
-- statement:
--   An affine hyperplane `{x | ⟪u, x⟫ = c}` in the plane, with nonzero normal `u`, has
--   Lebesgue measure zero. The hyperplane is a translate of the kernel of the (nonzero) linear
--   functional `⟪u, ·⟫`, which is a proper submodule and hence Haar-null.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/HalfSpace.lean#L41-L75
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/HalfSpace.lean#L41-L75

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_43.hex_f6.Def_NRR_Geometry_ConvexBody_HalfspaceCut
import Definitions.hex_0e.hex_69.Def_NRR_HalfSpace
set_option autoImplicit true
open NRR
open scoped RealInnerProductSpace
open NRR NRR.Halfspace

theorem NRR.Halfspace.hyperplane_null {u : E2} (hu : u ≠ 0) (c : ℝ) :
    MeasureTheory.volume {x : E2 | ⟪u, x⟫ = c} = 0 := by sorry
