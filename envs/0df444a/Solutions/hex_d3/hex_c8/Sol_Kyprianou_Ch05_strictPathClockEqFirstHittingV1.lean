-- Prove2me | solution 1 for Kyprianou.Ch05.strictPathClockEqFirstHittingV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:55:34.1391+00:00
-- url     : https://prove2.me/submissions/14ffbed0-7107-4b80-91af-3884a5bc8682

import Mathlib
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology
/-- The Chapter 3 open first-hitting time and the measurable Chapter 5 strict passage clock have the same defining infimum on monotone paths starting at zero. -/
theorem solution
    {Omega : Type} (Y : NNReal → Omega → ℝ) (w : Omega) (x : ℝ)
    (hx : 0 < x) (hm : Monotone (fun t => Y t w)) (hz : Y 0 w = 0)
    (T : ℝ × (NNReal → ℝ) → ENNReal)
    (hT : ∀ x f, 0 < x → Monotone f → f 0 = 0 →
      T (x,f) = sInf ((fun t : NNReal => (t : ENNReal)) ''
        {t : NNReal | 0 < t ∧ x < f t})) :
    (show ENNReal from Kyprianou.Ch03.firstHittingTime Y (Ioi x) w) =
      T (x,fun t => Y t w) := by
  rw [hT x _ hx hm hz]
  rfl
