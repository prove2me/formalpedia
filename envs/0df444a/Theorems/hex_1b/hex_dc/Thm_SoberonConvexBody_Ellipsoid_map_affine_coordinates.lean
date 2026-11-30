-- Prove2me | Theorems.hex_1b.hex_dc.Thm_SoberonConvexBody_Ellipsoid_map_affine_coordinates
-- name    : SoberonConvexBody.Ellipsoid.map_affine_coordinates
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:49:55.240133+00:00
-- url     : https://prove2.me/theorems/1bdc9884-4431-41fc-b27a-04652e0743d9
-- title:
--   Ellipsoid: map affine coordinates
-- statement:
--   The Ellipsoid construction uses the map affine coordinates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/AffineBall.lean#L55-L65
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/AffineBall.lean#L55-L65

import Definitions.hex_48.hex_bd.Def_SoberonConvexBody_EllipsoidExpansion
import Definitions.hex_0a.hex_1b.Def_SoberonConvexBody_PolarGeneral
import Definitions.hex_1a.hex_0e.Def_SoberonConvexBody_AffineBall
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Ellipsoid
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry NearIdentity

theorem SoberonConvexBody.Ellipsoid.map_affine_coordinates (e : E4 ≃ₗ[Real] E4) (t : E4) :
    Measure.map (fun x => e x-t) (volume : Measure E4) =
      ENNReal.ofReal (jacobian e) • volume := by sorry
