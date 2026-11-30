-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.continuousMaximumClockUniquenessCore
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-29T20:46:42.088981+00:00
-- url     : https://prove2.me/submissions/fd6691dd-ca45-420a-acd9-83c9d029f333
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Theorems.hex_0b.hex_2c.Thm_Kyprianou_Ch06_WorkerC_continuousMaximumClockInverseProportionality
import Theorems.hex_43.hex_4f.Thm_Kyprianou_Ch06_WorkerC_maximumClockProportionalityFromInverse
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real)
      (B : Set Omega),
      (∀ i, MeasurableSet (A i)) →
      @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k,
          X (s + times i) omega - X s omega ∈ A i)} =
      P B *
        P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) :
    IsRegularFor P X 0 (Set.Ici 0) →
    ∀ L L' : NNReal → Omega → NNReal,
      IsContinuousLocalTimeAtMaximum P F X L →
      IsContinuousLocalTimeAtMaximum P F X L' →
      ∃ c : NNReal, 0 < c ∧
        ∀ᵐ omega ∂P, ∀ t : NNReal,
          L' t omega = c * L t omega := by
  intro hreg L L' hL hL'
  obtain ⟨c, hcpos, hgc⟩ :=
    Kyprianou.Ch06.WorkerC.continuousMaximumClockInverseProportionality
      P F X hX hF hComplete hAdapted hIndependentOfPast hreg L L' hL hL'
  refine ⟨c, hcpos, ?_⟩
  filter_upwards [hL.2.2.1, hL'.2.2.1, hgc] with omega hω hω' hωc
  intro t
  exact Kyprianou.Ch06.WorkerC.maximumClockProportionalityFromInverse X omega
    (fun u => L u omega) (fun u => L' u omega)
    hω.1 hω.2.1 hω.2.2.1 hω.2.2.2
    hω'.1 hω'.2.1 hω'.2.2.1 hω'.2.2.2
    c hωc t
