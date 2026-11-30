-- Prove2me | Theorems.hex_13.hex_95.Thm_SoberonConvexBody_Ellipsoid_ambientCharacter_angular
-- name    : SoberonConvexBody.Ellipsoid.ambientCharacter_angular
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:49:26.877136+00:00
-- url     : https://prove2.me/theorems/139560f7-ac03-4e29-b391-0ad30061a46a
-- title:
--   Ellipsoid: ambient Character angular
-- statement:
--   The Ellipsoid construction uses the ambient Character angular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/AffineBall.lean#L31-L36
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/AffineBall.lean#L31-L36

import Definitions.hex_48.hex_bd.Def_SoberonConvexBody_EllipsoidExpansion
import Definitions.hex_0a.hex_1b.Def_SoberonConvexBody_PolarGeneral
import Definitions.hex_1a.hex_0e.Def_SoberonConvexBody_AffineBall
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Ellipsoid
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry NearIdentity

theorem SoberonConvexBody.Ellipsoid.ambientCharacter_angular (I : Walsh4.Index) (r : Real) (hr : 0 < r)
    (x : E4) : ambientCharacter I (r • x) = ambientCharacter I x := by sorry
