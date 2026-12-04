-- Prove2me | solution 1 for renewalTailConvolutionGivesUniformIntervalBoundV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T17:14:26.688774+00:00
-- url     : https://prove2.me/submissions/ef0dec0e-2b89-45c2-a746-07389d190ca4

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution
    (U H : Measure ℝ) [SFinite H]
    (hNorm : Measure.map (fun z : ℝ × ℝ => z.1 + z.2) (U.prod H) =
      volume.restrict (Ici (0:ℝ))) (x h : ℝ) (hh : 0 < h) :
    U (Ioc x (x+h)) * H (Icc 0 h) ≤ ENNReal.ofReal (2*h) := by
  let add (z : ℝ × ℝ) := z.1 + z.2
  have hAdd : Measurable add := measurable_fst.add measurable_snd
  calc
    U (Ioc x (x+h)) * H (Icc 0 h) = (U.prod H) ((Ioc x (x+h)) ×ˢ (Icc 0 h)) :=
      (Measure.prod_prod _ _).symm
    _ ≤ (U.prod H) (add ⁻¹' Ioc x (x+2*h)) := by
      apply measure_mono
      intro z hz
      change x < z.1+z.2 ∧ z.1+z.2 ≤ x+2*h
      rcases hz with ⟨⟨hx,hy⟩,⟨hz,hw⟩⟩
      exact ⟨by linarith,by linarith⟩
    _ = Measure.map add (U.prod H) (Ioc x (x+2*h)) :=
      (Measure.map_apply hAdd measurableSet_Ioc).symm
    _ = (volume.restrict (Ici (0:ℝ))) (Ioc x (x+2*h)) := by rw [show Measure.map add (U.prod H) = volume.restrict (Ici (0:ℝ)) from hNorm]
    _ ≤ volume (Ioc x (x+2*h)) := Measure.restrict_le_self _
    _ = ENNReal.ofReal (2*h) := by rw [Real.volume_Ioc,show x+2*h-x=2*h by ring]
