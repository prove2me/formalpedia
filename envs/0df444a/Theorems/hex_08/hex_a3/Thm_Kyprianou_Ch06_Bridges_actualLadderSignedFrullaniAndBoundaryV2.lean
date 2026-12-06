-- Prove2me | Theorems.hex_08.hex_a3.Thm_Kyprianou_Ch06_Bridges_actualLadderSignedFrullaniAndBoundaryV2
-- name    : Kyprianou.Ch06.Bridges.actualLadderSignedFrullaniAndBoundaryV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T00:05:43.287386+00:00
-- url     : https://prove2.me/theorems/08a36a96-6294-56d2-b8c8-f0cd298dbecc
-- title:
--   Signed Frullani and normalised ladder exponent product
-- statement:
--   There are common positive constants giving both strictly signed Frullani representations and the associated positive-rate and zero-rate product normalisation.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.16, canonical V2

import Mathlib
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_55.hex_ae.Def_Kyprianou_Ch06_AdmissibleWienerHopfFactor
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06.Bridges

theorem actualLadderSignedFrullaniAndBoundaryV2
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Lup Ldown : NNReal → Omega → NNReal)
    (e : Omega → NNReal) (p : Real)
    (psi : Real → Complex)
    (kappa kappaHat : Complex → Complex → Complex)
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
        P {omega | ∀ i : Fin m, X (times i) omega ∈ A i})
    (hPsi : ∀ (t : NNReal) (theta : Real),
      (∫ omega,
        Complex.exp (Complex.I *
          (↑(theta * X t omega) : Complex)) ∂P) =
        Complex.exp (-(↑(t : Real) : Complex) * psi theta))
    (hKappa : ∀ (alpha beta : Complex),
      0 ≤ alpha.re → 0 ≤ beta.re → ∀ t : NNReal,
      (∫ omega,
        let tau := inverseLocalTime Lup t omega
        if tau = ⊤ then (0 : Complex)
        else Complex.exp (
          -alpha * (↑((tau.untopD 0 : NNReal) : Real) : Complex) -
          beta * (↑(runningMaximum X (tau.untopD 0) omega) : Complex))
          ∂P) =
        Complex.exp (-(↑(t : Real) : Complex) * kappa alpha beta))
    (hKappaHat : ∀ (alpha beta : Complex),
      0 ≤ alpha.re → 0 ≤ beta.re → ∀ t : NNReal,
      (∫ omega,
        let tau := inverseLocalTime Ldown t omega
        if tau = ⊤ then (0 : Complex)
        else Complex.exp (
          -alpha * (↑((tau.untopD 0 : NNReal) : Real) : Complex) -
          beta * (↑(runningMaximum (fun s w => -X s w)
            (tau.untopD 0) omega) : Complex))
          ∂P) =
        Complex.exp (-(↑(t : Real) : Complex) * kappaHat alpha beta))
    (hKappaHolomorphic : ∀ alpha : Complex, 0 < alpha.re →
      DifferentiableOn Complex (fun beta => kappa alpha beta)
        {beta : Complex | 0 < beta.re})
    (hKappaHatHolomorphic : ∀ alpha : Complex, 0 < alpha.re →
      DifferentiableOn Complex (fun beta => kappaHat alpha beta)
        {beta : Complex | 0 < beta.re})
    (hKappaContinuous : ContinuousOn
      (fun ab : Complex × Complex => kappa ab.1 ab.2)
      {ab | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re})
    (hKappaHatContinuous : ContinuousOn
      (fun ab : Complex × Complex => kappaHat ab.1 ab.2)
      {ab | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re}) :
    let high : Omega → Real := fun omega =>
      runningMaximum X (e omega) omega
    let low : Omega → Real := fun omega =>
      -runningMaximum (fun t w => -X t w) (e omega) omega
    -- The compact completed graph admits an extremum even at a left limit.
    let G : Omega → NNReal := fun omega =>
      sSup {r : NNReal | r ≤ e omega ∧
        ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e omega ∧
          |(u : Real) - (r : Real)| < eps ∧ high omega - eps < X u omega}
    let D : Omega → NNReal := fun omega =>
      sSup {r : NNReal | r ≤ e omega ∧
        ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e omega ∧
          |(u : Real) - (r : Real)| < eps ∧ X u omega < low omega + eps}
    let positivePair : Omega → NNReal × Real := fun omega =>
      (G omega, high omega)
    let negativePair : Omega → NNReal × Real := fun omega =>
      (e omega - G omega, X (e omega) omega - high omega)
    let muPlus : Measure (NNReal × Real) :=
      Measure.map positivePair P
    let muMinus : Measure (NNReal × Real) :=
      Measure.map negativePair P
    (∃ kPos kNeg : Real, 0 < kPos ∧ 0 < kNeg ∧
       (∀ alpha beta : Complex, 0 < alpha.re → 0 ≤ beta.re →
         kappa alpha beta =
           (↑kPos : Complex) * Complex.exp (
             ∫ t in Set.Ioi (0 : Real),
               ∫ omega,
                 if 0 < X t.toNNReal omega then
                   (Complex.exp (↑(-t) : Complex) -
                     Complex.exp (
                       -(alpha * (↑t : Complex)) -
                       (beta *
                         (↑(X t.toNNReal omega) : Complex)))) /
                     (↑t : Complex)
                 else (0 : Complex) ∂P ∂volume)) ∧
       (∀ alpha beta : Complex, 0 < alpha.re → 0 ≤ beta.re →
         kappaHat alpha beta =
           (↑kNeg : Complex) * Complex.exp (
             ∫ t in Set.Ioi (0 : Real),
               ∫ omega,
                 if X t.toNNReal omega < 0 then
                   (Complex.exp (↑(-t) : Complex) -
                     Complex.exp (
                       -(alpha * (↑t : Complex)) +
                       (beta *
                         (↑(X t.toNNReal omega) : Complex)))) /
                     (↑t : Complex)
                 else (0 : Complex) ∂P ∂volume)) ∧
       -- (iv) The same normalisation controls the product and boundary.
       (∀ r : Real, 0 < r →
         kappa (↑r : Complex) 0 * kappaHat (↑r : Complex) 0 =
           (↑(kPos * kNeg * r) : Complex)) ∧
       (∀ theta : Real,
         (↑(kPos * kNeg) : Complex) * psi theta =
           kappa 0 (-Complex.I * (↑theta : Complex)) *
             kappaHat 0 (Complex.I * (↑theta : Complex)))) := by
  sorry

end Kyprianou.Ch06.Bridges
