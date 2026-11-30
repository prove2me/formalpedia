-- Prove2me | Theorems.hex_1e.hex_98.Thm_SoberonConvexBody_BallCompactness_isCompact_configs
-- name    : SoberonConvexBody.BallCompactness.isCompact_configs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:59:32.644772+00:00
-- url     : https://prove2.me/theorems/1e98e582-f3a5-5159-932a-54126e177eb0
-- title:
--   Ball Compactness: is Compact configs
-- statement:
--   The Ball Compactness construction uses the is Compact configs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallCompactness.lean#L178-L180
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallCompactness.lean#L178-L180

import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
import Definitions.hex_88.hex_cd.Def_SoberonConvexBody_BallCompactness
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallCompactness
open Set MeasureTheory Filter
open scoped BigOperators Topology
open Tensors SphereGeometry BallLocal BallReflection

theorem SoberonConvexBody.BallCompactness.isCompact_configs : IsCompact compactConfigs := by sorry
