-- Prove2me | Theorems.hex_1b.hex_49.Thm_SoberonConvexBody_norm_pos_smul_unitSphere
-- name    : SoberonConvexBody.norm_pos_smul_unitSphere
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:44:05.215975+00:00
-- url     : https://prove2.me/theorems/1b49684d-f55c-47ce-b408-44f36b43d7fb
-- title:
--   Soberon Convex Body: norm pos smul unit Sphere
-- statement:
--   The norm of a positive radial scaling of a unit vector is the radius.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L377-L381
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L377-L381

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

theorem SoberonConvexBody.norm_pos_smul_unitSphere
    (u : Metric.sphere (0 : E4) 1) (r : Set.Ioi (0 : ℝ)) :
    ‖(r : ℝ) • (u : E4)‖ = (r : ℝ) := by sorry
