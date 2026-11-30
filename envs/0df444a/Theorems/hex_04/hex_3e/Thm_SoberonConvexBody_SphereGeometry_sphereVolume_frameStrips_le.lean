-- Prove2me | Theorems.hex_04.hex_3e.Thm_SoberonConvexBody_SphereGeometry_sphereVolume_frameStrips_le
-- name    : SoberonConvexBody.SphereGeometry.sphereVolume_frameStrips_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:03:14.066135+00:00
-- url     : https://prove2.me/theorems/043eb546-5b3f-5d66-848d-171067759a29
-- title:
--   Sphere Geometry: sphere Volume frame Strips le
-- statement:
--   The Sphere Geometry construction uses the sphere Volume frame Strips le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereBounds.lean#L146-L166
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereBounds.lean#L146-L166

import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_f1.hex_2e.Def_SoberonConvexBody_SphereBounds
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators

theorem SoberonConvexBody.SphereGeometry.sphereVolume_frameStrips_le (q : Fin 4 -> V) (hq : Tensors.IsONFrame q)
    (h : Real) (hh : 0 ≤ h) :
    sphereVolume (frameStrips q h) ≤ ENNReal.ofReal (256 * h) := by sorry
