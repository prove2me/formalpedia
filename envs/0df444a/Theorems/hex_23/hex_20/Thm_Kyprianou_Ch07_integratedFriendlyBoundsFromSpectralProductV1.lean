-- Prove2me | Theorems.hex_23.hex_20.Thm_Kyprianou_Ch07_integratedFriendlyBoundsFromSpectralProductV1
-- name    : Kyprianou.Ch07.integratedFriendlyBoundsFromSpectralProductV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T09:12:14.043745+00:00
-- url     : https://prove2.me/theorems/23208593-b9fa-5713-89d1-e80aa63dc815
-- title:
--   Integrated Vigon bounds from the normalised driftless spectral product
-- statement:
--   Let the two ladder-height jump measures and the positive and reflected negative jump measures be supported on the positive half-line. Assume finite ladder first moments and finite second moments for the original jump measures. If their spectral product has zero ascending drift and descending drift $e$, then convolution of the two ladder jump tails gives the integrated negative jump tail and is bounded by the integrated positive jump tail on the other side.
-- source:
--   Doney (2007), Fluctuation Theory for Lévy Processes, §6.4, Theorem 20; integrated friendly-identity argument.

import Mathlib.Analysis.LConvolution
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch07.integratedFriendlyBoundsFromSpectralProductV1
    (ν μ A B : Measure ℝ) [SFinite ν] [SFinite μ] [SFinite A] [SFinite B]
    (e : NNReal)
    (hν : ν (Iic 0) = 0) (hμ : μ (Iic 0) = 0)
    (hA : A (Iic 0) = 0) (hB : B (Iic 0) = 0)
    (mν : (∫⁻ z, ENNReal.ofReal (max z 0) ∂ν) < ⊤)
    (mμ : (∫⁻ z, ENNReal.ofReal (max z 0) ∂μ) < ⊤)
    (mA : (∫⁻ z, ENNReal.ofReal ((max z 0)^2) ∂A) < ⊤)
    (mB : (∫⁻ z, ENNReal.ofReal ((max z 0)^2) ∂B) < ⊤)
    (hWH : ∀ θ : ℝ, let c := (θ:ℂ)*Complex.I
      (∫ z, (1-Complex.exp (c*(z:ℂ))) ∂ν) *
        (((e:ℝ):ℂ)*c + ∫ z, (1-Complex.exp (-c*(z:ℂ))) ∂μ) =
      -((∫ z, (Complex.exp (c*(z:ℂ))-1-c*(z:ℂ)) ∂A) +
        (∫ z, (Complex.exp (-c*(z:ℂ))-1+c*(z:ℂ)) ∂B))) :
    ∀ x : ℝ, 0 < x →
      (∫⁻ u in Ioi 0, ν (Ioi (x+u))*μ (Ioi u) ∂volume) ≤
        (∫⁻ z, ENNReal.ofReal (z-x) ∂A) ∧
      (∫⁻ z, ENNReal.ofReal (z-x) ∂B) =
        (∫⁻ u in Ioi 0, ν (Ioi u)*μ (Ioi (x+u)) ∂volume) := by sorry
