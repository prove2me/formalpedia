-- Prove2me | Theorems.hex_0c.hex_49.Thm_SoberonConvexBody_SphereGeometry_sphereVolume_frameStrip_le
-- name    : SoberonConvexBody.SphereGeometry.sphereVolume_frameStrip_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:02:56.875132+00:00
-- url     : https://prove2.me/theorems/0c49a7ea-cbba-5087-b811-cd41a412a483
-- title:
--   Sphere Geometry: sphere Volume frame Strip le
-- statement:
--   The Sphere Geometry construction uses the sphere Volume frame Strip le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereBounds.lean#L126-L144
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereBounds.lean#L126-L144

import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_f1.hex_2e.Def_SoberonConvexBody_SphereBounds
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators

theorem SoberonConvexBody.SphereGeometry.sphereVolume_frameStrip_le (q : Fin 4 -> V) (hq : Tensors.IsONFrame q)
    (i : Fin 4) (h : Real) (hh : 0 ≤ h) :
    sphereVolume {u : UnitSphere | |inner Real (u : V) (q i)| ≤ h}
      ≤ ENNReal.ofReal (64 * h) := by sorry
