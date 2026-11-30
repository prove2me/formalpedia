-- Prove2me | Theorems.hex_48.hex_05.Thm_SoberonConvexBody_BallLocalization_localization
-- name    : SoberonConvexBody.BallLocalization.localization
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:00:31.909863+00:00
-- url     : https://prove2.me/theorems/48052061-37d7-5cbe-8f01-47cae5f9071d
-- title:
--   Ball Localization: localization
-- statement:
--   The sum defect is linearly controlled by the low coefficients of the ball.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallLocalization.lean#L46-L155
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallLocalization.lean#L46-L155

import Definitions.hex_88.hex_cd.Def_SoberonConvexBody_BallCompactness
import Definitions.hex_c8.hex_fe.Def_SoberonConvexBody_QuantitativeFrame
import Definitions.hex_32.hex_05.Def_SoberonConvexBody_BallLocalization
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallLocalization
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry BallLocal BallCompactness

theorem SoberonConvexBody.BallLocalization.localization :
    ∃ b0 C : Real, 0 < b0 ∧ 0 < C ∧
      forall b c, 0 ≤ b -> b < b0 -> UnitCfg c ->
        (forall I : Walsh4.Index, I.Nonempty -> I.card ≤ 2 ->
          |walsh ballMeasure c I| ≤ b) ->
        ∃ q : Fin 4 -> E4, IsONFrame q ∧
          (forall i, |c.offset i| ≤ C*b) ∧
          (forall i, norm (c.normal i-q i) ≤ C*b) := by sorry
