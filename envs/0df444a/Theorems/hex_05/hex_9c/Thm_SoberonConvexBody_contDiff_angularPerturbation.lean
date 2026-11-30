-- Prove2me | Theorems.hex_05.hex_9c.Thm_SoberonConvexBody_contDiff_angularPerturbation
-- name    : SoberonConvexBody.contDiff_angularPerturbation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:42:52.93322+00:00
-- url     : https://prove2.me/theorems/059c0e76-f2e5-5a92-863c-48c29c2a8b94
-- title:
--   Soberon Convex Body: cont Diff angular Perturbation
-- statement:
--   The angular perturbation is smooth as a polynomial on the ambient space.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L71-L74
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L71-L74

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

theorem SoberonConvexBody.contDiff_angularPerturbation (tau : ℝ) :
    ContDiff ℝ ⊤ (angularPerturbation tau) := by sorry
