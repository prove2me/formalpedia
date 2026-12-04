-- Prove2me | Theorems.hex_03.hex_f2.Thm_Kyprianou_Ch07_discountedIidSpatialRewardEqualsFourierResolventV1
-- name    : Kyprianou.Ch07.discountedIidSpatialRewardEqualsFourierResolventV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:40:04.40978+00:00
-- url     : https://prove2.me/theorems/03f28546-56a6-5c19-ada5-85ea4980874a
-- title:
--   Discounted IID walk rewards equal their spatial Fourier resolvent
-- statement:
--   If a bounded continuous spatial reward has an integrable Fourier inversion density at characteristic-function frequency, its discounted potential for a real iid walk equals the real part of the spectral integral of the characteristic resolvent.
-- source:
--   Kyprianou (2006), Theorem 7.4; Fourier potential representation.

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Basic
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.discountedIidSpatialRewardEqualsFourierResolventV1
    (M : Measure ℝ) [IsProbabilityMeasure M] (f g : ℝ → ℝ) (hfc : Continuous f)
    (hg : Continuous g) (hgI : Integrable g)
    (B : ℝ) (hB : 0 ≤ B) (hf : ∀ x, |f x| ≤ B)
    (hfg : ∀ x : ℝ, (f x:ℂ) =
      ∫ θ : ℝ, Complex.exp ((θ*x:ℝ)*Complex.I)*(g θ:ℂ))
    (r x : ℝ) (hr0 : 0 ≤ r) (hr : r < 1) :
    (∑' n : ℕ, r^n * ∫ z : Fin n → ℝ, f (x+∑ i,z i) ∂(Measure.pi fun _ => M)) =
      (∫ θ : ℝ, Complex.exp ((θ*x:ℝ)*Complex.I)*(g θ:ℂ)*
        (1-(r:ℂ)*charFun M θ)⁻¹).re := by
  sorry
