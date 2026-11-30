-- Prove2me | Theorems.hex_17.hex_7c.Thm_SoberonConvexBody_norm_coe_unitSphere
-- name    : SoberonConvexBody.norm_coe_unitSphere
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:42:33.400372+00:00
-- url     : https://prove2.me/theorems/177ccc90-69ca-50b3-a0d3-2f3ea5a72e95
-- title:
--   Soberon Convex Body: norm coe unit Sphere
-- statement:
--   The norm of a point of the unit sphere, after coercion to the ambient
--   space, is one.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L363-L365
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L363-L365

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
import Definitions.hex_dc.hex_1f.Def_SoberonConvexBody_Tensors
import Definitions.hex_2e.hex_23.Def_SoberonConvexBody_FrameGeometry
import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators

theorem SoberonConvexBody.norm_coe_unitSphere
    (u : Metric.sphere (0 : E4) 1) : ‖(u : E4)‖ = 1 := by sorry
