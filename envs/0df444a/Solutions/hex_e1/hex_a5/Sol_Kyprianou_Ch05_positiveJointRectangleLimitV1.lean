-- Prove2me | solution 1 for Kyprianou.Ch05.positiveJointRectangleLimitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:29:39.868316+00:00
-- url     : https://prove2.me/submissions/00fa5d8e-5cbb-41b3-b56d-922d28b1f3de

import Theorems.hex_71.hex_af.Thm_Kyprianou_Ch05_rectangleFromJointTailsRealV1
import Theorems.hex_03.hex_12.Thm_Kyprianou_Ch05_jointTailFourTermLimitV1
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false
/-- Use finite inclusion-exclusion and convergence of the four joint tails. -/
theorem solution
    {I : Type} (l : Filter I) (M : I → Measure (Real × Real))
    (R : Measure (Real × Real)) [IsFiniteMeasure R]
    (hFin : ∀ᶠ i in l, IsFiniteMeasure (M i))
    (hTail : ∀ a b : Real, 0 < a → 0 ≤ b →
      Tendsto (fun i => (M i (Ioi a ×ˢ Ioi b)).toReal) l
        (nhds (R (Ioi a ×ˢ Ioi b)).toReal))
    (a A b B : Real) (ha : 0 < a) (haA : a < A) (hb : 0 ≤ b) (hbB : b < B) :
    Tendsto (fun i => (M i (Ioc a A ×ˢ Ioc b B)).toReal) l
      (nhds (R (Ioc a A ×ˢ Ioc b B)).toReal) := by
  rw [Kyprianou.Ch05.rectangleFromJointTailsRealV1 R a A b B haA hbB]
  have h := Kyprianou.Ch05.jointTailFourTermLimitV1 l _ _ _ _ _ _ _ _
    (hTail a b ha hb) (hTail A b (ha.trans haA) hb)
    (hTail a B ha (hb.trans hbB.le)) (hTail A B (ha.trans haA) (hb.trans hbB.le))
  apply h.congr'
  filter_upwards [hFin] with i hi
  letI : IsFiniteMeasure (M i) := hi
  exact (Kyprianou.Ch05.rectangleFromJointTailsRealV1 (M i) a A b B haA hbB).symm
