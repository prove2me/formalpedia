-- Prove2me | Theorems.hex_1c.hex_08.Thm_HKOT23_FiniteDecoder_precision_and_power_budget
-- name    : HKOT23.FiniteDecoder.precision_and_power_budget
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T10:17:24.479397+00:00
-- url     : https://prove2.me/theorems/1c08ab81-3095-5652-9818-e19f5a39a57e
-- title:
--   Logarithmic precision and exponent for finite HKOT recovery
-- statement:
--   Choose dyadic precision and a power exponent that meet both the rounding tolerance and the spectral separation threshold. Their sum grows logarithmically in dimension divided by the failure parameter.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib

open Classical in
theorem HKOT23.FiniteDecoder.precision_and_power_budget (d : ℕ) (hd : 1 ≤ d) (τ : ℝ) (hτ : 0 < τ) (hτ' : τ ≤ 1) :
    let x := (d:ℝ)/τ
    let r₀ := Real.sqrt τ/2000
    ∃ f k : ℕ,
      2*(d:ℝ)/(2:ℝ)^f ≤ r₀/((d:ℝ)+1) ∧
      400*(d:ℝ)/Real.sqrt τ ≤ (2:ℝ)^(k+1) ∧
      (f:ℝ)+(k+1:ℕ) ≤
        (2*(Real.log 8000+2)/Real.log 2+3)*(1+Real.log x) := by sorry
