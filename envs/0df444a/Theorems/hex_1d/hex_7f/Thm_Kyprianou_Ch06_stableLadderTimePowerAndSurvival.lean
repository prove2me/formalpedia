-- Prove2me | Theorems.hex_1d.hex_7f.Thm_Kyprianou_Ch06_stableLadderTimePowerAndSurvival
-- name    : Kyprianou.Ch06.stableLadderTimePowerAndSurvival
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T22:34:21.825674+00:00
-- url     : https://prove2.me/theorems/1d7fa9bd-2f58-56c0-a09e-ff83ffab519e
-- title:
--   Stable ascending ladder-time survival and power exponent
-- statement:
--   Stable ascending ladder-time survival and power exponent
-- source:
--   Kyprianou (2006), Exercise 6.6(i)–(ii), printed p. 176; two-up PDF p. 93. T=0 boundary correction documented in source issues.; exact component of Kyprianou.Ch06.spectrallyNegativeStablePositivityAndSupremumV2

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06

theorem stableLadderTimePowerAndSurvival
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (alpha : Real) (kappa : NNReal → Real)
    (hAlpha : 1 < alpha ∧ alpha < 2)
    (hX : IsRealLevyProcess P X)
    (hStable : ∀ (t : NNReal) (lambda : Real), 0 ≤ lambda →
      (∫ omega,
        Real.exp (lambda * X t omega) ∂P) =
        Real.exp ((t : Real) * (lambda ^ alpha)))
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
    (hKappa : ∀ (s q : NNReal),
      (∫ omega,
        let tau := inverseLocalTime L s omega
        if tau = ⊤ then (0 : Real) else
          Real.exp (-((q : Real) * (↑(tau.untopD 0) : Real))) ∂P) =
        Real.exp (-(s : Real) * kappa q)) :
    (∀ᵐ omega ∂P, ∀ s : NNReal, inverseLocalTime L s omega ≠ ⊤) ∧
    (∃ c : Real, 0 < c ∧
      ∀ q : NNReal, kappa q = c * ((q : Real) ^ (1 / alpha))) := by
  sorry

end Kyprianou.Ch06
