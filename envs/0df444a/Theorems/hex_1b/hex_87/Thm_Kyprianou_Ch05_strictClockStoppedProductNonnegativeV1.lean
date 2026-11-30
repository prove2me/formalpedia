-- Prove2me | Theorems.hex_1b.hex_87.Thm_Kyprianou_Ch05_strictClockStoppedProductNonnegativeV1
-- name    : Kyprianou.Ch05.strictClockStoppedProductNonnegativeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T23:43:52.384985+00:00
-- url     : https://prove2.me/theorems/1b870650-11c9-46fb-9bf7-2577cd50dfe2
-- title:
--   Stopped time and landing mark product law for nonnegative levels
-- statement:
--   The complete-space first-hitting product law transfers through completion for all nonnegative levels. The measurable strict clock equals the first hitting clock by the defining infimum, including level zero; the finite-clock hypothesis supplies the same almost-sure clock agreement used for the established positive-level result.
-- source:
--   Kyprianou (2006), Exercise 5.5, supporting stopped-path identity

import Mathlib
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology

theorem Kyprianou.Ch05.strictClockStoppedProductNonnegativeV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (hY : IsLevyProcess Y P)
    (hm : ∀ᵐ w ∂P, Monotone (fun t => Y t w))
    (x : ℝ) (hx : 0 ≤ x)
    (T : ℝ × (NNReal → ℝ) → ENNReal) (hTm : Measurable T)
    (hT : ∀ x f, 0 ≤ x → Monotone f → f 0 = 0 →
      T (x,f) = sInf ((fun t : NNReal => (t : ENNReal)) ''
        {t : NNReal | 0 < t ∧ x < f t}))
    (hfin : ∀ᵐ w ∂P, T (x,fun t => Y t w) ≠ ⊤) :
    let r := fun w => (T (x,fun t => Y t w)).toNNReal
    let I := fun w => (r w,Y (r w) w)
    let V := fun w u => Y (r w+u) w-Y (r w) w
    P.map (fun w => (I w,V w)) = (P.map I).prod (P.map (fun w u => Y u w)) := by sorry
