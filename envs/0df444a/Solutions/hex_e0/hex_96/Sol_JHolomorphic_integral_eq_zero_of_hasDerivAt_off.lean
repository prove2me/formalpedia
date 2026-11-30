-- Prove2me | solution 1 for JHolomorphic.integral_eq_zero_of_hasDerivAt_off
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-30T16:10:49.384559+00:00
-- url     : https://prove2.me/submissions/2198c430-50de-4d6e-a9fd-b88a33bca96b

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Order.Compact



namespace JHolomorphic

open MeasureTheory Set Filter Topology

theorem integral_eq_zero_of_hasDerivAt_off_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g g' : ℝ → E} (r₀ : ℝ) (hg : Continuous g)
    (hgc : HasCompactSupport g) (hd : ∀ r, r ≠ r₀ → HasDerivAt g (g' r) r)
    (hi : Integrable g') : ∫ r, g' r = 0 := by
  have h0 : Tendsto g (Filter.cocompact ℝ) (𝓝 0) := hgc.is_zero_at_infty
  have htop : Tendsto g atTop (𝓝 0) := h0.mono_left atTop_le_cocompact
  have hbot : Tendsto g atBot (𝓝 0) := h0.mono_left atBot_le_cocompact
  have h1 := integral_Iic_of_hasDerivAt_of_tendsto hg.continuousWithinAt
    (fun r hr => hd r (ne_of_lt hr)) hi.integrableOn hbot
  have h2 := integral_Ioi_of_hasDerivAt_of_tendsto hg.continuousWithinAt
    (fun r hr => hd r (ne_of_gt hr)) hi.integrableOn htop
  rw [← intervalIntegral.integral_Iic_add_Ioi hi.integrableOn hi.integrableOn, h1, h2]
  abel

end JHolomorphic

open JHolomorphic

open MeasureTheory Set Filter Topology

theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g g' : ℝ → E} (r₀ : ℝ) (hg : Continuous g)
    (hgc : HasCompactSupport g) (hd : ∀ r, r ≠ r₀ → HasDerivAt g (g' r) r)
    (hi : Integrable g') : ∫ r, g' r = 0 :=
  integral_eq_zero_of_hasDerivAt_off_aux r₀ hg hgc hd hi
