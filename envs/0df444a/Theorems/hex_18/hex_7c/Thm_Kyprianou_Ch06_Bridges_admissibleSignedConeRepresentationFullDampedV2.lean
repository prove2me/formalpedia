-- Prove2me | Theorems.hex_18.hex_7c.Thm_Kyprianou_Ch06_Bridges_admissibleSignedConeRepresentationFullDampedV2
-- name    : Kyprianou.Ch06.Bridges.admissibleSignedConeRepresentationFullDampedV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:51:47.908981+00:00
-- url     : https://prove2.me/theorems/187c9e94-986a-5fa7-afe9-0ff5cf3bb0c2
-- title:
--   Full closed-half-plane transform representation of an admissible signed factor
-- statement:
--   The compact cone directional measure yields a finite-variation jump representation and nonnegative drift; the closed-half-plane extension gives the full damped transform as well as the characteristic transform and drift bounds.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Mathlib
import Definitions.hex_55.hex_ae.Def_Kyprianou_Ch06_AdmissibleWienerHopfFactor
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.admissibleSignedConeRepresentationFullDampedV2 (positive : Bool) (mu : Measure (NNReal × Real))
    (h : IsAdmissibleWienerHopfFactor positive mu) :
    ∃ (d b : Real) (J : Measure (NNReal × Real)),
      0 ≤ d ∧ 0 ≤ b ∧ J {(0,0)} = 0 ∧
      J {z | if positive then z.2 < 0 else 0 < z.2} = 0 ∧
      Integrable (fun z => min 1 ((z.1 : Real) + |z.2|)) J ∧
      (∀ v t : Real, Integrable (fun z => Complex.exp (Complex.I *
        (↑(v*(z.1 : Real)+t*z.2) : Complex))-1) J) ∧
      (∀ s : Real, 0 ≤ s →
        (∫ z, Real.exp (-s*(z.1 : Real)) ∂mu) ≤ Real.exp (-s*d)) ∧
      (∀ s : Real, 0 ≤ s →
        (∫ z, Real.exp (-s*|z.2|) ∂mu) ≤ Real.exp (-s*b)) ∧
      (∀ v t : Real,
        (∫ z, Complex.exp (Complex.I * (↑(v*(z.1 : Real)+t*z.2) : Complex)) ∂mu) =
          Complex.exp (Complex.I * (↑(v*d+t*(if positive then b else -b)) : Complex) +
            ∫ z, Complex.exp (Complex.I *
              (↑(v*(z.1 : Real)+t*z.2) : Complex))-1 ∂J)) ∧
      (∀ a c : Complex, 0 ≤ a.re → 0 ≤ c.re →
        Integrable (fun z => Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex))-1) J ∧
        (∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex)) ∂mu) =
        Complex.exp (-a*(d : Complex)-c*(b : Complex) +
          ∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex))-1 ∂J)) := by
  sorry
