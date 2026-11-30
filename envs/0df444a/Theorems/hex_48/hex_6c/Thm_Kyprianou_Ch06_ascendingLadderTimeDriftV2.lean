-- Prove2me | Theorems.hex_48.hex_6c.Thm_Kyprianou_Ch06_ascendingLadderTimeDriftV2
-- name    : Kyprianou.Ch06.ascendingLadderTimeDriftV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T20:48:44.071127+00:00
-- url     : https://prove2.me/theorems/486c3793-5ff2-542d-84a5-b099e2b6edd5
-- title:
--   Corollary 6.11: drift of ascending ladder time (source and measurability correction)
-- statement:
--   Under the law of a Lévy process with admissible local time L at its maximum, assume the ordinary-time occupation identity ∫₀ᵗ 1(X_s=runningSup_s)ds=aL_t. Show that the right inverse of local time, the ascending ladder-time subordinator of Theorem 6.10, has deterministic drift coefficient a. The drift is formalised through its almost-sure slope at time zero and admits a=0. The actual killed ladder-time Lévy exponent has drift a and the pathwise slope is a, with survival near zero.
-- source:
--   Kyprianou (2006), Corollary 6.11, printed p. 153; physical PDF p. 82; Theorem 6.8 occupation constant.

import Mathlib
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06

/-- Corollary 6.11: the ladder-time subordinator has drift equal to the
coefficient a relating ordinary time at the running supremum and local
time. Drift is identified from the small-time slope of its inverse-clock
sample paths, including the case of zero drift. -/
theorem ascendingLadderTimeDriftV2
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (a : NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} =
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (hOccupation : ∀ᵐ omega ∂P, ∀ t : NNReal,
      (∫ s in Set.Icc (0 : NNReal) t,
        if X s omega = runningMaximum X s omega
        then (1 : Real) else 0 ∂(Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real))))) =
          (a : Real) * (L t omega : Real)) :
    let isTimeExponent := fun (kill d : NNReal) (nu : Measure NNReal) =>
      nu {0} = 0 ∧
      (∫⁻ y : NNReal, ENNReal.ofReal (min 1 (y : Real)) ∂nu) < ⊤ ∧
      ∀ s q : NNReal,
        (∫ omega,
          let tau := inverseLocalTime L s omega
          if tau = ⊤ then (0 : Real) else
            Real.exp (-(q : Real) * (↑(tau.untopD 0) : Real)) ∂P) =
          Real.exp (-(s : Real) * ((kill : Real) +
            (d : Real) * (q : Real) +
            (∫⁻ y : NNReal, ENNReal.ofReal
              (1 - Real.exp (-(q : Real) * (y : Real))) ∂nu).toReal))
    (∃ (kill : NNReal) (nu : Measure NNReal), isTimeExponent kill a nu) ∧
    (∀ (kill d : NNReal) (nu : Measure NNReal),
      isTimeExponent kill d nu → d = a) ∧
    (∀ᵐ omega ∂P, (∃ delta : NNReal, 0 < delta ∧
      ∀ s : NNReal, s < delta → inverseLocalTime L s omega ≠ ⊤) ∧
      Tendsto (fun t : NNReal =>
        (inverseLocalTime L t omega).untopD 0 / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds a)) := by
  sorry

end Kyprianou.Ch06
