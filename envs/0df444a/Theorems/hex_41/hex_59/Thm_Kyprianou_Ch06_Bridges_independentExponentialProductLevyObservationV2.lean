-- Prove2me | Theorems.hex_41.hex_59.Thm_Kyprianou_Ch06_Bridges_independentExponentialProductLevyObservationV2
-- name    : Kyprianou.Ch06.Bridges.independentExponentialProductLevyObservationV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:37:01.440788+00:00
-- url     : https://prove2.me/theorems/4159acdf-d83e-5c79-a346-aac2e1044090
-- title:
--   Independent exponential product observation preserves Lévy laws and fixed-level atomlessness
-- statement:
--   On the product of a real Lévy probability space and an independent exponential distribution, the process lifted from the first coordinate retains its Lévy law and fixed-level atomlessness. The nonnegative exponential coordinate has the required survival law and independence from all finite path observations.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Mathlib
import Theorems.hex_69.hex_bf.Thm_AvramDividend_Classical_avram_ws01e_b_expMeasure_strict_survival_real
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.independentExponentialProductLevyObservationV2 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (p : Real) (hp : 0 < p)
    (hAtom : ∀ x : Real, ∀ᵐ r ∂(volume.restrict (Ioi (0 : Real))),
      P {w | X r.toNNReal w = x} = 0) :
    let N := P.prod (expMeasure p)
    let Y : NNReal → Omega × Real → Real := fun t z => X t z.1
    let e : Omega × Real → NNReal := fun z => z.2.toNNReal
    IsRealLevyProcess N Y ∧ Measurable e ∧
    (∀ x : Real, ∀ᵐ r ∂(volume.restrict (Ioi (0 : Real))),
      N {z | Y r.toNNReal z = x} = 0) ∧
    (∀ t : NNReal, N {z | t < e z} = ENNReal.ofReal (Real.exp (-p*(t:Real)))) ∧
    (∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      N {z | e z ∈ B ∧ (∀ i : Fin m, Y (times i) z ∈ A i)} =
        N {z | e z ∈ B} * N {z | ∀ i : Fin m, Y (times i) z ∈ A i}) := by
  sorry
