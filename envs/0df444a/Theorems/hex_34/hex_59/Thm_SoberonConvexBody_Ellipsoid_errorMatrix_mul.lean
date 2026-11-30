-- Prove2me | Theorems.hex_34.hex_59.Thm_SoberonConvexBody_Ellipsoid_errorMatrix_mul
-- name    : SoberonConvexBody.Ellipsoid.errorMatrix_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:51:34.963128+00:00
-- url     : https://prove2.me/theorems/34595510-5725-4ac5-99c6-1f73d44f868e
-- title:
--   Ellipsoid: error Matrix mul
-- statement:
--   The Ellipsoid construction uses the error Matrix mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/AffineBall.lean#L126-L138
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/AffineBall.lean#L126-L138

import Definitions.hex_48.hex_bd.Def_SoberonConvexBody_EllipsoidExpansion
import Definitions.hex_0a.hex_1b.Def_SoberonConvexBody_PolarGeneral
import Definitions.hex_1a.hex_0e.Def_SoberonConvexBody_AffineBall
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Ellipsoid
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry NearIdentity

theorem SoberonConvexBody.Ellipsoid.errorMatrix_mul (e : E4 ≃ₗ[Real] E4) (x : E4) (i : Fin 4) :
    (e x-x) i = ∑ j : Fin 4, errorMatrix e i j*x j := by sorry
