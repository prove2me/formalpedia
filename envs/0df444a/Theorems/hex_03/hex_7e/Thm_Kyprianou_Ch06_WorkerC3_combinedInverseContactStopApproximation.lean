-- Prove2me | Theorems.hex_03.hex_7e.Thm_Kyprianou_Ch06_WorkerC3_combinedInverseContactStopApproximation
-- name    : Kyprianou.Ch06.WorkerC3.combinedInverseContactStopApproximation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T07:29:34.818647+00:00
-- url     : https://prove2.me/theorems/037e1747-f607-5de3-9394-749bb364d347
-- title:
--   Approximate the combined inverse by raw-filtration contact stopping times
-- statement:
--   In the negative-irregular case, there is a physical maximum-occupation clock A and a combined-clock inverse T. The inverse admits a decreasing sequence of stopping times in the original filtration, each of which is a maximum-contact time almost surely, and the sequence converges to T. The strict-past measurability needed for the approximation follows from the right-envelope filtration theorem.
-- source:
--   The Proved right-envelope strict-past measurability, occupation-positive inverse-tail construction, and raw contact-observation approximation results.

import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_43.hex_1c.Thm_Kyprianou_Ch06_WorkerC3_constructOccupationPositiveInverseTail
import Theorems.hex_ad.hex_cf.Thm_Kyprianou_Ch06_WorkerC3_rawFiltrationRightEnvelope
import Theorems.hex_c4.hex_16.Thm_Kyprianou_Ch06_WorkerC_rawObservationApproximationOfPositiveContactTail
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC3.combinedInverseContactStopApproximation
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsContinuousLocalTimeAtMaximum P F X L)
    (hNegativeIrregular : IsIrregularFor P X 0 (Set.Iio 0))
    (r : NNReal) :
    ∃ A : NNReal → Omega → NNReal,
      IsContinuousLocalTimeAtMaximum P F X A ∧
      ∃ T : Omega → WithTop NNReal,
        let G (t : NNReal) := ⨅ u : {u : NNReal // t < u}, F u.val
        let C (t : NNReal) (w : Omega) := L t w + A t w
        IsStopTime G T ∧
        (∀ᵐ w ∂P, T w = inverseLocalTime C r w) ∧
        ∃ R : Nat → Omega → WithTop NNReal,
          (∀ n, IsStopTime F (R n)) ∧
          (∀ w, Antitone (fun n => R n w)) ∧
          (∀ n, P {w | R n w ≠ ⊤ ∧
            X ((R n w).untopD 0) w ≠
              runningMaximum X ((R n w).untopD 0) w} = 0) ∧
          (∀ n, @MeasurableSet Omega (InformationAtStop F (R n))
            {w | R n w ≠ ⊤}) ∧
          (∀ᵐ w ∂P, (∀ n, R n w ≠ ⊤ → T w < R n w) ∧
            (∀ n, T w ≤ R n w) ∧
            Tendsto (fun n => R n w) atTop (nhds (T w))) := by
  sorry
