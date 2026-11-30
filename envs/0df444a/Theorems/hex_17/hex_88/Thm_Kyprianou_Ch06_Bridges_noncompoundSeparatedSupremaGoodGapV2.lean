-- Prove2me | Theorems.hex_17.hex_88.Thm_Kyprianou_Ch06_Bridges_noncompoundSeparatedSupremaGoodGapV2
-- name    : Kyprianou.Ch06.Bridges.noncompoundSeparatedSupremaGoodGapV2
-- status  : Open
-- author  : @WillR
-- created : 2026-11-29T22:12:28.824138+00:00
-- url     : https://prove2.me/theorems/17887560-f35e-5d6e-a071-2c058c2eb80e
-- title:
--   Dense good separation gaps for extrema at an independent exponential horizon
-- statement:
--   For each pair of deterministic times a<b, a deterministic c strictly between them can be chosen so that, almost surely on survival to c, the two disjoint interval maxima and the two disjoint interval minima differ. Choose the gap length using the fixed-level marginal atomlessness theorem and Fubini against the time-independent comparison law of the past drawdown minus the fresh future supremum at a memoryless exponential horizon.
-- source:
--   Kyprianou (2006), Theorem 6.16; uniqueness of the completed extrema

import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_55.hex_ae.Def_Kyprianou_Ch06_AdmissibleWienerHopfFactor
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.noncompoundSeparatedSupremaGoodGapV2
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Lup Ldown : NNReal → Omega → NNReal)
    (e : Omega → NNReal) (p : Real)
    (hp : 0 < p)
    (hX : IsRealLevyProcess P X)
    (hNonCompound : ¬ IsCompoundPoissonProcess P X)
    (hLup : IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hLdown :
      IsAdmissibleLocalTimeAtMaximum P F
        (fun t omega => -X t omega) Ldown)
    (hExpMeas : Measurable e)
    (hExp : ∀ t : NNReal,
      P {omega | t < e omega} =
        ENNReal.ofReal (Real.exp (-p * (t : Real))))
    (hExpIndependent : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {omega | e omega ∈ B ∧
        (∀ i : Fin m, X (times i) omega ∈ A i)} =
        P {omega | e omega ∈ B} *
        P {omega | ∀ i : Fin m, X (times i) omega ∈ A i}) :
    ∀ a b : NNReal, a < b → ∃ c : NNReal, a < c ∧ c < b ∧
      ∀ᵐ w ∂P, c ≤ e w →
        sSup ((fun t => X t w) '' Set.Icc 0 a) ≠
          sSup ((fun t => X t w) '' Set.Icc c (e w)) ∧
        sSup ((fun t => -X t w) '' Set.Icc 0 a) ≠
          sSup ((fun t => -X t w) '' Set.Icc c (e w)) := by
  sorry
