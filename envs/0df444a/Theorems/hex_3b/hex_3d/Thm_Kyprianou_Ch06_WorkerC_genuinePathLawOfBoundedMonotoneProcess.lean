-- Prove2me | Theorems.hex_3b.hex_3d.Thm_Kyprianou_Ch06_WorkerC_genuinePathLawOfBoundedMonotoneProcess
-- name    : Kyprianou.Ch06.WorkerC.genuinePathLawOfBoundedMonotoneProcess
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T19:16:16.655627+00:00
-- url     : https://prove2.me/theorems/3b3d7f5e-b0b4-5683-a8e2-5ba18bbe5d04
-- title:
--   Genuine path law from bounded monotone process
-- statement:
--   A coordinate law consistent with bounded-horizon monotone right-continuous process laws, starting at zero, has an exact lift to the genuine bivariate monotone cadlag path subtype.
-- source:
--   Kyprianou Chapter 6 Worker C: killed ladder representation

import Theorems.hex_1b.hex_05.Thm_Kyprianou_Ch06_WorkerC_genuineBivariatePathLawOfModification
import Theorems.hex_22.hex_27.Thm_Kyprianou_Ch06_WorkerC_rightEnvelopeCadlag
import Theorems.hex_d7.hex_92.Thm_Kyprianou_Ch06_WorkerC_normalisedRightEnvelopeModification
open MeasureTheory Set Filter
open scoped NNReal Topology
set_option autoImplicit false

/-- A consistent family of bounded monotone right-continuous laws induces a
probability measure on the genuine bivariate path subtype. -/

theorem Kyprianou.Ch06.WorkerC.genuinePathLawOfBoundedMonotoneProcess {Omega : Type} [MeasurableSpace Omega]
    (R : NNReal → Measure Omega) (Q : Measure (NNReal → NNReal × NNReal))
    [IsProbabilityMeasure Q]
    (Y : NNReal → Omega → NNReal × NNReal) (hY : ∀ t, Measurable (Y t))
    (hLaw : ∀ H : NNReal, Q.map (fun z t => z (min t H)) =
      (R H).map (fun w t => Y (min t H) w))
    (hGood : ∀ H : NNReal, ∀ᵐ w ∂R H,
      Monotone (fun t => (Y (min t H) w).1) ∧
      Monotone (fun t => (Y (min t H) w).2) ∧
      ∀ t, ContinuousWithinAt (fun u => Y (min u H) w) (Ici t) t)
    (h0 : ∀ᵐ z ∂Q, z 0 = (0,0))
    (d : Nat → NNReal)
    (hd : ∀ a b : NNReal, a < b → ∃ i, a < d i ∧ d i < b) :
    let Path := {p : NNReal → NNReal × NNReal //
      p 0 = (0,0) ∧ Monotone (fun t => (p t).1) ∧
      Monotone (fun t => (p t).2) ∧
      ∀ t, ContinuousWithinAt p (Ici t) t ∧
        (t = 0 ∨ ∃ x, Tendsto p (nhdsWithin t (Iio t)) (nhds x))}
    ∃ P : Measure Path, IsProbabilityMeasure P ∧ Measure.map Subtype.val P = Q := by
  sorry
