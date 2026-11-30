-- Prove2me | Theorems.hex_16.hex_04.Thm_SoberonConvexBody_BallLocal_high_quadratic_flatness
-- name    : SoberonConvexBody.BallLocal.high_quadratic_flatness
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:57:46.660548+00:00
-- url     : https://prove2.me/theorems/1604cbc0-9b85-5e1e-8c5d-882c022344f4
-- title:
--   Ball Local: high quadratic flatness
-- statement:
--   The Ball Local construction uses the high quadratic flatness property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallLocal.lean#L163-L181
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallLocal.lean#L163-L181

import Definitions.hex_1a.hex_0e.Def_SoberonConvexBody_AffineBall
import Definitions.hex_23.hex_48.Def_SoberonConvexBody_ShellStability
import Definitions.hex_65.hex_d2.Def_SoberonConvexBody_BallLocal
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallLocal
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry NearIdentity Ellipsoid

theorem SoberonConvexBody.BallLocal.high_quadratic_flatness :
    ∃ delta C : Real, 0 < delta ∧ 0 < C ∧
      forall d c q, 0 ≤ d -> d < delta -> UnitCfg c -> IsONFrame q ->
        (forall i, |c.offset i| ≤ d) -> (forall i, norm (c.normal i-q i) ≤ d) ->
        norm (highWalsh ballMeasure c) ≤ C*d^2 := by sorry
