-- Prove2me | Theorems.hex_12.hex_e3.Thm_SoberonConvexBody_RadialLocalization_robust_localization
-- name    : SoberonConvexBody.RadialLocalization.robust_localization
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:02:41.858116+00:00
-- url     : https://prove2.me/theorems/12e329fe-1691-580d-ac57-842fa1a7de54
-- title:
--   Radial Localization: robust localization
-- statement:
--   The Radial Localization construction uses the robust localization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/RadialLocalization.lean#L66-L117
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/RadialLocalization.lean#L66-L117

import Definitions.hex_32.hex_05.Def_SoberonConvexBody_BallLocalization
import Definitions.hex_f2.hex_a7.Def_SoberonConvexBody_Stability
import Definitions.hex_72.hex_73.Def_SoberonConvexBody_RadialLocalization
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.RadialLocalization
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry ShellBounds BallLocal

theorem SoberonConvexBody.RadialLocalization.robust_localization (tau A : Real) (hA : 0 ≤ A) :
    ∃ eps0 C : Real, 0 < eps0 ∧ 0 < C ∧
      forall eps c, |eps| < eps0 -> UnitCfg c ->
        (forall I : Walsh4.Index, I.Nonempty -> I.card ≤ 2 ->
          |walsh (radialMeasure tau eps) c I| ≤ A*eps^2) ->
        ∃ q : Fin 4 -> E4, IsONFrame q ∧
          (forall i, |c.offset i| ≤ C*|eps|) ∧
          (forall i, norm (c.normal i-q i) ≤ C*|eps|) := by sorry
