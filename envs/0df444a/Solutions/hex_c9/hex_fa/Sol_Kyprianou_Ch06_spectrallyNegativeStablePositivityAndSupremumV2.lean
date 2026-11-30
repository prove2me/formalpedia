-- Prove2me | solution 1 for Kyprianou.Ch06.spectrallyNegativeStablePositivityAndSupremumV2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T22:37:01.112246+00:00
-- url     : https://prove2.me/submissions/63b98dc8-252a-42a4-b82e-b6bc032055ba
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_1d.hex_7f.Thm_Kyprianou_Ch06_stableLadderTimePowerAndSurvival
import Theorems.hex_65.hex_0a.Thm_Kyprianou_Ch06_stablePositiveMarginalProbability
import Theorems.hex_ca.hex_64.Thm_Kyprianou_Ch06_stableSupremumMittagLeffler
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06
theorem solution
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
      ∀ q : NNReal, kappa q = c * ((q : Real) ^ (1 / alpha))) ∧
    (∀ t : NNReal, 0 < t →
      P {omega | 0 ≤ X t omega} =
        ENNReal.ofReal (1 / alpha)) ∧
    (∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega,
        Real.exp (-theta * runningMaximum X t omega) ∂P) =
        ∑' n : Nat,
          ((-theta * ((t : Real) ^ (1 / alpha))) ^ n) /
            Real.Gamma (1 + (n : Real) / alpha)) := by
  obtain ⟨hs,hk⟩ := stableLadderTimePowerAndSurvival P F X L alpha kappa hAlpha hX hStable hL hComplete hAdapted hIndependentOfPast hKappa
  exact ⟨hs,hk,stablePositiveMarginalProbability P X alpha hAlpha hX hStable,stableSupremumMittagLeffler P X alpha hAlpha hX hStable⟩
