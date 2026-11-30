-- Prove2me | Theorems.hex_02.hex_6a.Thm_SoberonConvexBody_Ellipsoid_integral_radius_remainder
-- name    : SoberonConvexBody.Ellipsoid.integral_radius_remainder
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:51:40.845958+00:00
-- url     : https://prove2.me/theorems/026a5e24-9e62-464f-8d72-78b1ddbacf83
-- title:
--   Ellipsoid: integral radius remainder
-- statement:
--   Uniform bound on the difference of the sphere integrals.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/AffineBall.lean#L162-L187
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/AffineBall.lean#L162-L187

import Definitions.hex_48.hex_bd.Def_SoberonConvexBody_EllipsoidExpansion
import Definitions.hex_0a.hex_1b.Def_SoberonConvexBody_PolarGeneral
import Definitions.hex_1a.hex_0e.Def_SoberonConvexBody_AffineBall
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Ellipsoid
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry NearIdentity

theorem SoberonConvexBody.Ellipsoid.integral_radius_remainder (e : E4 ≃ₗ[Real] E4) (t : E4) (beta : Real)
    (hb0 : 0 ≤ beta) (hb : beta ≤ 1/800)
    (he : forall x, norm (e x-x) ≤ beta*norm x) (ht : norm t ≤ beta)
    (I : Walsh4.Index) :
    |(∫ u : UnitSphere, coordinateCharacter I u * radius e t u ^ 4 ∂sphereVolume)-
      (∫ u : UnitSphere, coordinateCharacter I u * firstPolynomial e t u ∂sphereVolume)|
      ≤ sphereVolume.real Set.univ * (13000*beta^2) := by sorry
