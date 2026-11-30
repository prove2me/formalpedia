-- Prove2me | solution 1 for Kyprianou.Ch06.geometricTimeRandomWalkWienerHopfFivePartsV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T22:34:49.793478+00:00
-- url     : https://prove2.me/submissions/99a8290c-e00b-4f43-b922-766523049b8f

import Theorems.hex_4c.hex_2a.Thm_Kyprianou_Ch06_geometricTimeRandomWalkSignedFactorsWithTies
import Theorems.hex_0e.hex_eb.Thm_Kyprianou_Ch06_geometricWalkAtomlessLadderConsequences
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.MeasurableSpace.Defs
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (Gamma : Omega → Nat)
    (p : Real) (hp : 0 < p ∧ p < 1)
    (hSMeas : ∀ n, Measurable (S n))
    (hGammaMeas : Measurable Gamma)
    (hZero : ∀ᵐ omega ∂P, S 0 omega = 0)
    (hIncrements : ∀ (k : Nat) (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {omega | ∀ i : Fin k,
        S ((i : Nat) + 1) omega - S (i : Nat) omega ∈ A i} =
        ∏ i : Fin k, P {omega | S 1 omega ∈ A i})
    (hGeo : ∀ n : Nat,
      P {omega | Gamma omega = n} =
        ENNReal.ofReal (p * (1 - p) ^ n))
    (hGeoIndependent : ∀ (n k : Nat)
      (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {omega | Gamma omega = n ∧
        (∀ i : Fin k, S ((i : Nat) + 1) omega -
          S (i : Nat) omega ∈ A i)} =
        P {omega | Gamma omega = n} *
        P {omega | ∀ i : Fin k,
          S ((i : Nat) + 1) omega -
            S (i : Nat) omega ∈ A i}) :
    let q : Real := 1 - p
    let high : Omega → Real := fun omega =>
      sSup ((fun n : Nat => S n omega) ''
        {n : Nat | n ≤ Gamma omega})
    let low : Omega → Real := fun omega =>
      sInf ((fun n : Nat => S n omega) ''
        {n : Nat | n ≤ Gamma omega})
    let G : Omega → Nat := fun omega =>
      sSup {n : Nat | n ≤ Gamma omega ∧
        S n omega = high omega}
    let D : Omega → Nat := fun omega =>
      sSup {n : Nat | n ≤ Gamma omega ∧
        S n omega = low omega}
    let Gfirst : Omega → Nat := fun omega =>
      sInf {n : Nat | n ≤ Gamma omega ∧ S n omega = high omega}
    let Dfirst : Omega → Nat := fun omega =>
      sInf {n : Nat | n ≤ Gamma omega ∧ S n omega = low omega}
    let N : Omega → WithTop Nat := fun omega =>
      sInf ((fun n : Nat => (n : WithTop Nat)) ''
        {n : Nat | 0 < n ∧ 0 < S n omega})
    let rho : ENNReal := P {omega |
      (Gamma omega : WithTop Nat) < N omega}
    Measurable high ∧ Measurable low ∧ Measurable G ∧
    Measurable D ∧ Measurable Gfirst ∧ Measurable Dfirst ∧ Measurable N ∧

    (∀ (s theta : Real), 0 < s → s ≤ 1 →
      (∫ omega, (↑(s ^ Gamma omega) : Complex) *
          Complex.exp (Complex.I * (↑(theta * S (Gamma omega) omega) : Complex)) ∂P) =
      Complex.exp (-
        ∑' n : Nat,
          ((↑(q ^ (n + 1) / (n + 1 : Real)) : Complex) *
            (1 - (↑(s ^ (n + 1)) : Complex) *
              (∫ omega, Complex.exp (Complex.I *
                  (↑(theta * S (n + 1) omega) : Complex))
                ∂P))))) ∧
    (∀ m : Nat, 0 < m →
      ∃ nu : Measure (Nat × Real),
        IsProbabilityMeasure nu ∧
        ∀ (s theta : Real), 0 < s → s ≤ 1 →
          (∫ omega, (↑(s ^ Gamma omega) : Complex) *
              Complex.exp (Complex.I * (↑(theta * S (Gamma omega) omega) : Complex)) ∂P) =
          (∫ z : Nat × Real, (↑(s ^ z.1) : Complex) *
              Complex.exp (Complex.I * (↑(theta * z.2) : Complex)) ∂nu) ^ m) ∧

    (∀ A B : Set (Nat × Real), MeasurableSet A → MeasurableSet B →
      P {omega | (Gfirst omega, S (Gfirst omega) omega) ∈ A ∧
        (Gamma omega - Gfirst omega, S (Gamma omega) omega - S (Gfirst omega) omega) ∈ B} =
      P {omega | (Gfirst omega, S (Gfirst omega) omega) ∈ A} *
      P {omega | (Gamma omega - Gfirst omega, S (Gamma omega) omega - S (Gfirst omega) omega) ∈ B}) ∧
    (Measure.map (fun omega => (Gamma omega - Gfirst omega,
      S (Gamma omega) omega - S (Gfirst omega) omega)) P =
      Measure.map (fun omega => (D omega, S (D omega) omega)) P) ∧
    (∀ (s theta : Real), 0 < s → s ≤ 1 →
      (∫ omega, (↑(s ^ Gfirst omega) : Complex) *
          Complex.exp (Complex.I * (↑(theta * S (Gfirst omega) omega) : Complex)) ∂P) =
      Complex.exp (-∑' n : Nat,
        (↑(q ^ (n + 1) / (n + 1 : Real)) : Complex) *
        (∫ omega, if 0 < S (n + 1) omega then
          1 - (↑(s ^ (n + 1)) : Complex) *
            Complex.exp (Complex.I * (↑(theta * S (n + 1) omega) : Complex))
          else (0 : Complex) ∂P))) ∧
    (∀ (s theta : Real), 0 < s → s ≤ 1 →
      (∫ omega, (↑(s ^ D omega) : Complex) *
          Complex.exp (Complex.I * (↑(theta * S (D omega) omega) : Complex)) ∂P) =
      Complex.exp (-∑' n : Nat,
        (↑(q ^ (n + 1) / (n + 1 : Real)) : Complex) *
        (∫ omega, if S (n + 1) omega ≤ 0 then
          1 - (↑(s ^ (n + 1)) : Complex) *
            Complex.exp (Complex.I * (↑(theta * S (n + 1) omega) : Complex))
          else (0 : Complex) ∂P))) ∧
    (∀ m : Nat, 0 < m →
      ∃ nu : Measure (Nat × Real), IsProbabilityMeasure nu ∧
        ∀ (s theta : Real), 0 < s → s ≤ 1 →
          (∫ omega, (↑(s ^ Gfirst omega) : Complex) *
          Complex.exp (Complex.I * (↑(theta * S (Gfirst omega) omega) : Complex)) ∂P) =
            (∫ z : Nat × Real, (↑(s ^ z.1) : Complex) *
              Complex.exp (Complex.I * (↑(theta * z.2) : Complex)) ∂nu) ^ m) ∧
    (∀ m : Nat, 0 < m →
      ∃ nu : Measure (Nat × Real), IsProbabilityMeasure nu ∧
        ∀ (s theta : Real), 0 < s → s ≤ 1 →
          (∫ omega, (↑(s ^ D omega) : Complex) *
          Complex.exp (Complex.I * (↑(theta * S (D omega) omega) : Complex)) ∂P) =
            (∫ z : Nat × Real, (↑(s ^ z.1) : Complex) *
              Complex.exp (Complex.I * (↑(theta * z.2) : Complex)) ∂nu) ^ m) ∧
    (∀ A B : Set (Nat × Real), MeasurableSet A → MeasurableSet B →
      P {omega | (G omega, S (G omega) omega) ∈ A ∧
        (Gamma omega - G omega, S (Gamma omega) omega - S (G omega) omega) ∈ B} =
      P {omega | (G omega, S (G omega) omega) ∈ A} *
      P {omega | (Gamma omega - G omega, S (Gamma omega) omega - S (G omega) omega) ∈ B}) ∧
    (Measure.map (fun omega => (Gamma omega - G omega,
      S (Gamma omega) omega - S (G omega) omega)) P =
      Measure.map (fun omega => (Dfirst omega, S (Dfirst omega) omega)) P) ∧
    (∀ (s theta : Real), 0 < s → s ≤ 1 →
      (∫ omega, (↑(s ^ G omega) : Complex) *
          Complex.exp (Complex.I * (↑(theta * S (G omega) omega) : Complex)) ∂P) =
      Complex.exp (-∑' n : Nat,
        (↑(q ^ (n + 1) / (n + 1 : Real)) : Complex) *
        (∫ omega, if 0 ≤ S (n + 1) omega then
          1 - (↑(s ^ (n + 1)) : Complex) *
            Complex.exp (Complex.I * (↑(theta * S (n + 1) omega) : Complex))
          else (0 : Complex) ∂P))) ∧
    (∀ (s theta : Real), 0 < s → s ≤ 1 →
      (∫ omega, (↑(s ^ Dfirst omega) : Complex) *
          Complex.exp (Complex.I * (↑(theta * S (Dfirst omega) omega) : Complex)) ∂P) =
      Complex.exp (-∑' n : Nat,
        (↑(q ^ (n + 1) / (n + 1 : Real)) : Complex) *
        (∫ omega, if S (n + 1) omega < 0 then
          1 - (↑(s ^ (n + 1)) : Complex) *
            Complex.exp (Complex.I * (↑(theta * S (n + 1) omega) : Complex))
          else (0 : Complex) ∂P))) ∧
    (∀ m : Nat, 0 < m →
      ∃ nu : Measure (Nat × Real), IsProbabilityMeasure nu ∧
        ∀ (s theta : Real), 0 < s → s ≤ 1 →
          (∫ omega, (↑(s ^ G omega) : Complex) *
          Complex.exp (Complex.I * (↑(theta * S (G omega) omega) : Complex)) ∂P) =
            (∫ z : Nat × Real, (↑(s ^ z.1) : Complex) *
              Complex.exp (Complex.I * (↑(theta * z.2) : Complex)) ∂nu) ^ m) ∧
    (∀ m : Nat, 0 < m →
      ∃ nu : Measure (Nat × Real), IsProbabilityMeasure nu ∧
        ∀ (s theta : Real), 0 < s → s ≤ 1 →
          (∫ omega, (↑(s ^ Dfirst omega) : Complex) *
          Complex.exp (Complex.I * (↑(theta * S (Dfirst omega) omega) : Complex)) ∂P) =
            (∫ z : Nat × Real, (↑(s ^ z.1) : Complex) *
              Complex.exp (Complex.I * (↑(theta * z.2) : Complex)) ∂nu) ^ m) ∧


    ((∀ x : Real, P {omega | S 1 omega = x} = 0) →
     (0 < P {omega | S 1 omega < 0} ∧
      0 < P {omega | 0 < S 1 omega}) →
    ((0 < rho ∧ rho < 1 ∧
      ∃ Q : Measure (Nat × (Nat → Nat × Real)),
        IsProbabilityMeasure Q ∧
        (∀ k : Nat,
          Q {z | z.1 = k} = rho * (1 - rho) ^ k) ∧
        (∀ (i : Nat) (A : Set (Nat × Real)),
          MeasurableSet A →
          Q {z | z.2 i ∈ A} =
            P {omega |
              N omega ≠ ⊤ ∧
              (N omega).untopD 0 ≤ Gamma omega ∧
              ((N omega).untopD 0,
                S ((N omega).untopD 0) omega) ∈ A} /
              (1 - rho)) ∧
        (∀ (k : Nat) (A : Fin k → Set (Nat × Real)),
          (∀ i, MeasurableSet (A i)) →
          Q {z | ∀ i : Fin k, z.2 i ∈ A i} =
            ∏ i : Fin k, Q {z | z.2 i ∈ A i}) ∧
        (∀ (k m : Nat) (A : Fin m → Set (Nat × Real)),
          (∀ i, MeasurableSet (A i)) →
          Q {z | z.1 = k ∧
            (∀ i : Fin m, z.2 i ∈ A i)} =
            Q {z | z.1 = k} *
            Q {z | ∀ i : Fin m, z.2 i ∈ A i}) ∧
        Measure.map (fun omega => (G omega, S (G omega) omega)) P =
          Measure.map
            (fun z : Nat × (Nat → Nat × Real) =>
              ∑ i ∈ Finset.range z.1, z.2 i) Q) ∧


    (∀ A B : Set (Nat × Real),
      MeasurableSet A → MeasurableSet B →
      P {omega | (G omega, S (G omega) omega) ∈ A ∧
        (Gamma omega - G omega,
          S (Gamma omega) omega - S (G omega) omega) ∈ B} =
        P {omega | (G omega, S (G omega) omega) ∈ A} *
        P {omega | (Gamma omega - G omega,
          S (Gamma omega) omega - S (G omega) omega) ∈ B}) ∧
    (∀ A : Set (Nat × Real), MeasurableSet A →
      P {omega | (Gamma omega - G omega,
        S (Gamma omega) omega - S (G omega) omega) ∈ A} =
      P {omega | (D omega, S (D omega) omega) ∈ A}) ∧

    (∀ (s theta : Real), 0 < s → s ≤ 1 →
      (∫ omega, (↑(s ^ G omega) : Complex) *
          Complex.exp (Complex.I * (↑(theta * S (G omega) omega) : Complex)) ∂P) =
      Complex.exp (-
        ∑' n : Nat,
          ((↑(q ^ (n + 1) / (n + 1 : Real)) : Complex) *
            (↑(P {omega | 0 < S (n + 1) omega}).toReal : Complex) -
          (↑(q ^ (n + 1) * s ^ (n + 1) /
            (n + 1 : Real)) : Complex) *
            (∫ omega, if 0 < S (n + 1) omega then
                Complex.exp (Complex.I * (↑(theta * S (n + 1) omega) : Complex))
              else (0 : Complex) ∂P)))) ∧

    (∀ (s theta : Real), 0 < s → s < 1 →
      (∫ omega, (↑(s ^ G omega) : Complex) *
          Complex.exp (Complex.I * (↑(theta * S (G omega) omega) : Complex)) ∂P) =
      (↑rho.toReal : Complex) /
        (1 - ∫ omega,
          if N omega = ⊤ then (0 : Complex)
          else (↑((q * s) ^ (N omega).untopD 0) : Complex) *
            Complex.exp (Complex.I * (↑(theta * S ((N omega).untopD 0) omega) : Complex))
          ∂P)) ∧
    (∀ (s theta : Real), 0 < s → s < 1 →
      (1 : Complex) /
        (1 - ∫ omega,
          if N omega = ⊤ then (0 : Complex)
          else (↑(s ^ (N omega).untopD 0) : Complex) *
            Complex.exp (Complex.I * (↑(theta * S ((N omega).untopD 0) omega) : Complex))
          ∂P) =
      Complex.exp (
        ∑' n : Nat,
          (↑(s ^ (n + 1) / (n + 1 : Real)) : Complex) *
            (∫ omega, if 0 < S (n + 1) omega then
                Complex.exp (Complex.I * (↑(theta * S (n + 1) omega) : Complex))
              else (0 : Complex) ∂P))))) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ :=
    Kyprianou.Ch06.geometricTimeRandomWalkSignedFactorsWithTies
      P S Gamma p hp hSMeas hGammaMeas hZero hIncrements hGeo hGeoIndependent
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, Kyprianou.Ch06.geometricWalkAtomlessLadderConsequences
      P S Gamma p hp hSMeas hGammaMeas hZero hIncrements hGeo hGeoIndependent⟩
