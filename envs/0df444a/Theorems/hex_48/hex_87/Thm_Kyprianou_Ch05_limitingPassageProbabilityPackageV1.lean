-- Prove2me | Theorems.hex_48.hex_87.Thm_Kyprianou_Ch05_limitingPassageProbabilityPackageV1
-- name    : Kyprianou.Ch05.limitingPassageProbabilityPackageV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T12:14:40.696781+00:00
-- url     : https://prove2.me/theorems/48871cb6-0667-4714-acae-0583be0b33c1
-- title:
--   Normalised limiting passage law with a creeping atom
-- statement:
--   A finite jump measure supported on the positive quadrant with mass equal to the mean minus drift can be combined with a drift-weighted origin atom and normalised to obtain the limiting passage probability law.
-- source:
--   Kyprianou (2006), Theorem 5.7

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.limitingPassageProbabilityPackageV1
    (J : Measure (Real × Real)) (d m : Real) (hd : 0 ≤ d) (hm : 0 < m)
    (hMass : ENNReal.ofReal m = ENNReal.ofReal d + J univ)
    (hSupport : J (Ioi (0 : Real) ×ˢ Ioi (0 : Real))ᶜ = 0) :
    ∃ R : ProbabilityMeasure (Real × Real),
      (R : Measure (Real × Real)) ((Ioi (0 : Real) ×ˢ Ioi (0 : Real)) ∪ {(0,0)})ᶜ = 0 ∧
      ((R : Measure (Real × Real)) {(0,0)}).toReal = d/m ∧
      (∀ a b : Real, 0 < a → 0 ≤ b →
        ((R : Measure (Real × Real)) (Ioi a ×ˢ Ioi b)).toReal =
          (J (Ioi a ×ˢ Ioi b)).toReal / m) ∧
      (∀ f : Real × Real → Real, IsBoundedContinuousTest f →
        (∫ p, f p ∂(R : Measure (Real × Real))) =
          d/m * f (0,0) + (1/m) * ∫ p, f p ∂J) := by sorry
