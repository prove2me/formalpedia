-- Prove2me | solution 1 for GRH.transport_endpoint_obstruction_with_margin
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T19:45:08.877521+00:00
-- url     : https://prove2.me/submissions/f0fac441-960b-49e4-94cb-507721a33a51

import Definitions.hex_06.hex_f6.Def_Transport_TunedEndpoint

open RH.Transport

theorem solution (p b m : ℝ)
    (h : ∀ δ x : ℝ, 1 / 50 ≤ δ → δ ≤ 3 / 4 → 0 ≤ x → x ≤ 1 / 2 →
      TunedEndpoint.generalEndpointExponent p b δ x ≤ -m) :
    p + (9967449200503305936 / 13285369518685303901 : ℝ) * m ≤ TunedEndpoint.screenUpper ∧
      ((1 / 1000000000000 : ℝ) ≤ m →
        (4374785348997 / 5000000000000 : ℝ) - (7 / 8 - p / 4) ≤ (2902602650661404877 / 66426847593426519505000000000000 : ℝ)) := by
  have h₁ := h TunedEndpoint.witnessDelta1 (1 / 2)
    (by norm_num [TunedEndpoint.witnessDelta1]) (by norm_num [TunedEndpoint.witnessDelta1])
    (by norm_num) (by norm_num)
  have h₂ := h TunedEndpoint.witnessDelta2 (1 / 2)
    (by norm_num [TunedEndpoint.witnessDelta2]) (by norm_num [TunedEndpoint.witnessDelta2])
    (by norm_num) (by norm_num)
  have cap : p + (9967449200503305936 / 13285369518685303901 : ℝ) * m ≤ TunedEndpoint.screenUpper := by
    norm_num [TunedEndpoint.generalEndpointExponent, TunedEndpoint.witnessDelta1,
      TunedEndpoint.witnessDelta2, TunedEndpoint.adaptiveCount, Endpoint.adaptiveCount,
      Endpoint.countDenominator, TunedEndpoint.screenUpper] at h₁ h₂ ⊢
    linarith only [h₁, h₂]
  refine ⟨cap, ?_⟩
  intro hm
  norm_num [TunedEndpoint.screenUpper] at cap
  linarith only [cap, hm]
