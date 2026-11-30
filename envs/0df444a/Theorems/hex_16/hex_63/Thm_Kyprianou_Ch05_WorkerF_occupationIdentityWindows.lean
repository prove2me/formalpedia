-- Prove2me | Theorems.hex_16.hex_63.Thm_Kyprianou_Ch05_WorkerF_occupationIdentityWindows
-- name    : Kyprianou.Ch05.WorkerF.occupationIdentityWindows
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T10:22:20.271983+00:00
-- url     : https://prove2.me/theorems/166355eb-9c91-4c93-a0d1-e6dc37b4a8b2
-- title:
--   occupationIdentityWindows
-- statement:
--   Integrate the occupation identity over positive windows using boundedness and measurability of the creeping probability. Rewrite the interval potential mass as a difference of strict tails.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.occupationIdentityWindows
    (V : Measure ℝ) [IsFiniteMeasure V] (p : ℝ → ℝ) (d : ℝ) (hd : 0 ≤ d)
    (hp : ∀ x : ℝ, 0 < x → 0 ≤ p x ∧ p x ≤ 1)
    (hm : Measurable (fun x : ℝ => if 0 < x then p x else 0))
    (hId : ((volume : Measure ℝ).restrict (Ioi 0)).withDensity
      (fun x => ENNReal.ofReal (p x)) = ENNReal.ofReal d • V.restrict (Ioi 0)) :
    ∀ x y : ℝ, 0 < x → x < y → IntegrableOn p (Ioo x y) ∧
      (∫ t in Ioo x y, p t) = d*((V (Ioi x)).toReal-(V (Ioi y)).toReal) := by
  sorry
