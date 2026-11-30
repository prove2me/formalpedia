-- Prove2me | Theorems.hex_40.hex_27.Thm_Kyprianou_Ch05_strictClockStoppedProductV1
-- name    : Kyprianou.Ch05.strictClockStoppedProductV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:57:23.190381+00:00
-- url     : https://prove2.me/theorems/4027e16a-5ba6-459c-8cdd-6289fe1f59cf
-- title:
--   strictClockStoppedProductV1
-- statement:
--   The completed-space first-hitting strong Markov law transfers to the original measure via almost-everywhere equality of the finite clocks and completion-map equality.
-- source:
--   Kyprianou (2006), Chapter 5, Lemmas 5.10–5.11

import Mathlib
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology

theorem Kyprianou.Ch05.strictClockStoppedProductV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (hY : IsLevyProcess Y P)
    (hm : ∀ᵐ w ∂P, Monotone (fun t => Y t w))
    (x : ℝ) (hx : 0 < x)
    (T : ℝ × (NNReal → ℝ) → ENNReal) (hTm : Measurable T)
    (hT : ∀ x f, 0 < x → Monotone f → f 0 = 0 →
      T (x,f) = sInf ((fun t : NNReal => (t : ENNReal)) ''
        {t : NNReal | 0 < t ∧ x < f t}))
    (hfin : ∀ᵐ w ∂P, T (x,fun t => Y t w) ≠ ⊤) :
    let r := fun w => (T (x,fun t => Y t w)).toNNReal
    let I := fun w => (r w,Y (r w) w)
    let V := fun w u => Y (r w+u) w-Y (r w) w
    P.map (fun w => (I w,V w)) = (P.map I).prod (P.map (fun w u => Y u w)) := by sorry
