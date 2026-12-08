-- Prove2me | Theorems.hex_13.hex_24.Thm_HKOT23_FiniteSampler_gate_energy_bounds_haar_displacement
-- name    : HKOT23.FiniteSampler.gate_energy_bounds_haar_displacement
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-08T19:20:17.716881+00:00
-- url     : https://prove2.me/theorems/13247e9e-8329-52f1-a6fe-fc7b8a681206
-- title:
--   Gate energy lower bound from short approximating words
-- statement:
--   On an invariant complement, suppose the average action of a probability ensemble vanishes. If each ensemble action on a vector admits a length-L approximation from a fixed finite set of isometric gates with relative error at most epsilon, then the sum of squared generator displacements times L squared is at least the squared vector norm times the square of one minus epsilon.
-- source:
--   Implementation auxiliary for finite tomography in Haah et al., https://arxiv.org/abs/2302.14066, Appendix C

import Mathlib
open MeasureTheory

theorem HKOT23.FiniteSampler.gate_energy_bounds_haar_displacement {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type*} [MeasurableSpace ι] (μ : Measure ι) [IsProbabilityMeasure μ]
    [CompleteSpace E] (gates : Finset (E →ₗᵢ[ℂ] E))
    (x : E) (u : ι → E →ₗᵢ[ℂ] E) (L : ℕ) (ε : ℝ)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hint : Integrable (fun i => u i x) μ)
    (hzero : ∫ i, u i x ∂μ = 0)
    (happrox : ∀ i, ∃ word : List (E →ₗᵢ[ℂ] E),
      word.length ≤ L ∧ (∀ g ∈ word, g ∈ gates) ∧
        ‖u i x - word.foldr (fun g y => g y) x‖ ≤ ε*‖x‖) :
    (1-ε)^2 * ‖x‖^2 ≤ (L:ℝ)^2 * (∑ g ∈ gates, ‖g x - x‖^2) := by sorry
