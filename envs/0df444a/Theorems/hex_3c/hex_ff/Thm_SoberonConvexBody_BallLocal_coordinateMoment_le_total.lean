-- Prove2me | Theorems.hex_3c.hex_ff.Thm_SoberonConvexBody_BallLocal_coordinateMoment_le_total
-- name    : SoberonConvexBody.BallLocal.coordinateMoment_le_total
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:51:20.348779+00:00
-- url     : https://prove2.me/theorems/3cff1d67-c209-55b3-9791-75197ce80f03
-- title:
--   Ball Local: coordinate Moment le total
-- statement:
--   The Ball Local construction uses the coordinate Moment le total property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallLocal.lean#L19-L25
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallLocal.lean#L19-L25

import Definitions.hex_1a.hex_0e.Def_SoberonConvexBody_AffineBall
import Definitions.hex_23.hex_48.Def_SoberonConvexBody_ShellStability
import Definitions.hex_65.hex_d2.Def_SoberonConvexBody_BallLocal
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallLocal
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry NearIdentity Ellipsoid

theorem SoberonConvexBody.BallLocal.coordinateMoment_le_total (I : Walsh4.Index) :
    coordinateMoment I ≤ sphereVolume.real Set.univ := by sorry
