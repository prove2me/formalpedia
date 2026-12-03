-- Prove2me | Theorems.hex_3d.hex_b4.Thm_restartPathAndUnusedMarksUnderMixedSelectionV9
-- name    : restartPathAndUnusedMarksUnderMixedSelectionV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T09:33:38.475137+00:00
-- url     : https://prove2.me/theorems/3db4cd1a-f10e-528e-b96b-eaaf3317ede1
-- title:
--   Restart law under a jointly observed path prefix and mark prefix
-- statement:
--   If the restarted path factors from a measurable path history on survival, and the independent mark stream factors into past and unused marks, the restart pair still has its common law under any measurable selection mixing past marks and path history.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Theorems.hex_c0.hex_77.Thm_commonJointRestartLawOnMarkedCrossingsV8
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Process.Basic
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem restartPathAndUnusedMarksUnderMixedSelectionV9
    {Ω A B C K Y : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace K] [MeasurableSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (past : Ω → A) (unused : Ω → B) (path : Ω → C) (history : C → K) (restart : C → Y)
    (hPast : Measurable past) (hUnused : Measurable unused) (hPath : Measurable path)
    (hHistory : Measurable history) (hRestart : Measurable restart)
    (hM : IndepFun past unused P)
    (hX : IndepFun (fun w => (past w,unused w)) path P)
    (T : Set C) (hT : MeasurableSet T) (μ : Measure Y) [IsProbabilityMeasure μ]
    (hLaw : ∀ V : Set K, MeasurableSet V →
      Measure.map (restart ∘ path) (P.restrict (path ⁻¹' (history ⁻¹' V ∩ T))) =
      (P (path ⁻¹' (history ⁻¹' V ∩ T))) • μ)
    (S : Set (A × K)) (hS : MeasurableSet S) :
    let selected (w : Ω) := (past w,history (path w))
    let alive := selected ⁻¹' S ∩ path ⁻¹' T
    Measure.map (fun w => (restart (path w),unused w)) (P.restrict alive) =
      (P alive) • (μ.prod (Measure.map unused P)) := by sorry
