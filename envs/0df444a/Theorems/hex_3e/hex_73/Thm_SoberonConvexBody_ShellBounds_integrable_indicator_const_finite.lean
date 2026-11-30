-- Prove2me | Theorems.hex_3e.hex_73.Thm_SoberonConvexBody_ShellBounds_integrable_indicator_const_finite
-- name    : SoberonConvexBody.ShellBounds.integrable_indicator_const_finite
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:50:35.502798+00:00
-- url     : https://prove2.me/theorems/3e731c32-82d4-5e0b-a13c-172708654cec
-- title:
--   Shell Bounds: integrable indicator const finite
-- statement:
--   The Shell Bounds construction uses the integrable indicator const finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/ShellStability.lean#L97-L103
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/ShellStability.lean#L97-L103

import Definitions.hex_a9.hex_ca.Def_SoberonConvexBody_ShellBounds
import Definitions.hex_23.hex_48.Def_SoberonConvexBody_ShellStability
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
open SoberonConvexBody.ShellBounds
open SphereGeometry

theorem SoberonConvexBody.ShellBounds.integrable_indicator_const_finite (A : Set E4) (hA : MeasurableSet A)
    (hfin : volume A ≠ ⊤) (a : Real) :
    Integrable (A.indicator (fun _ : E4 => a)) volume := by sorry
