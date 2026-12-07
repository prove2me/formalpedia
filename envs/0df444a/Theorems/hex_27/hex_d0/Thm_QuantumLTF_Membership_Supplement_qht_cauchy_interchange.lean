-- Prove2me | Theorems.hex_27.hex_d0.Thm_QuantumLTF_Membership_Supplement_qht_cauchy_interchange
-- name    : QuantumLTF.Membership.Supplement.qht_cauchy_interchange
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-06T21:18:10.899601+00:00
-- url     : https://prove2.me/theorems/27d03e14-51b4-5a35-900d-035b7993aa59
-- title:
--   Cauchy coefficient extraction commutes with weighted integration
-- statement:
--   For a family of entire functions and a weighted integral that is also entire, assume absolute integrability on the product of the integration line and the parameter circle. Then the derivative of any order at the center commutes with that weighted integral. This permits extracting the Hermite coefficient after applying a Fourier transform to a Gaussian generating function.
-- source:
--   Hermite circuit formalization for Theorem 5.2 of Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3

import Mathlib
open MeasureTheory
open Complex
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem QuantumLTF.Membership.Supplement.qht_cauchy_interchange (k : ℕ) (u : ℝ → ℂ) (G : ℝ → ℂ → ℂ)
    (hG : ∀ x, Differentiable ℂ (G x))
    (hF : Differentiable ℂ (fun z => ∫ x, u x * G x z))
    (hprod : Integrable (fun p : ℝ × ℝ =>
      u p.1 * (deriv (circleMap 0 1) p.2 *
        ((1/(circleMap 0 1 p.2)^(k+1))*G p.1 (circleMap 0 1 p.2))))
      (volume.prod (volume.restrict (Set.Icc 0 (2*Real.pi))))) :
    (∫ x, u x * iteratedDeriv k (G x) 0) =
      iteratedDeriv k (fun z => ∫ x, u x * G x z) 0 := by sorry
