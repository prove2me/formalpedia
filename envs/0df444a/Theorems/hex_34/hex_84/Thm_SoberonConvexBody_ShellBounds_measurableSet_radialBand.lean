-- Prove2me | Theorems.hex_34.hex_84.Thm_SoberonConvexBody_ShellBounds_measurableSet_radialBand
-- name    : SoberonConvexBody.ShellBounds.measurableSet_radialBand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:51:57.679704+00:00
-- url     : https://prove2.me/theorems/3484ed39-73bb-54e5-a8f3-545658ab05d3
-- title:
--   Shell Bounds: measurable Set radial Band
-- statement:
--   The Shell Bounds construction uses the measurable Set radial Band property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/ShellBounds.lean#L76-L79
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/ShellBounds.lean#L76-L79

import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Definitions.hex_f1.hex_2e.Def_SoberonConvexBody_SphereBounds
import Definitions.hex_a9.hex_ca.Def_SoberonConvexBody_ShellBounds
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
open SoberonConvexBody.ShellBounds
open SphereGeometry

theorem SoberonConvexBody.ShellBounds.measurableSet_radialBand (a b : Real) : MeasurableSet (radialBand a b) := by sorry
