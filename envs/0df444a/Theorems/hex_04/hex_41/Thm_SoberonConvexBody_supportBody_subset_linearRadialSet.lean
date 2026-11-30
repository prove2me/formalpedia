-- Prove2me | Theorems.hex_04.hex_41.Thm_SoberonConvexBody_supportBody_subset_linearRadialSet
-- name    : SoberonConvexBody.supportBody_subset_linearRadialSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:45:05.182841+00:00
-- url     : https://prove2.me/theorems/0441d95c-60c0-5f12-8837-40feba634ce7
-- title:
--   Soberon Convex Body: support Body subset linear Radial Set
-- statement:
--   Every point of the Wulff body lies below the support radius in its own
--   radial direction.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L182-L193
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L182-L193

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

theorem SoberonConvexBody.supportBody_subset_linearRadialSet (tau eps : ℝ) :
    supportBody tau eps ⊆ linearRadialSet tau eps := by sorry
