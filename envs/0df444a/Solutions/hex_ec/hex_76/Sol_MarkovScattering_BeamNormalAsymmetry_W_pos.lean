-- Prove2me | solution 1 for MarkovScattering.BeamNormalAsymmetry.W_pos
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:21:03.55521+00:00
-- url     : https://prove2.me/submissions/eded248c-eaf1-40e7-815f-c8fbf7b503a4

import Definitions.hex_b1.hex_1d.Def_MarkovScattering_BeamNormal
open MarkovScattering.BeamNormalAsymmetry
open Real Filter Topology
namespace MarkovScattering.BeamNormalAsymmetry
lemma sin_pos {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) : 0 < Real.sin θ :=
  Real.sin_pos_of_pos_of_lt_pi h0 hπ
end MarkovScattering.BeamNormalAsymmetry

theorem solution {κ θ : ℝ} (hκ : 0 ≤ κ) (h0 : 0 < θ) (hπ : θ < π) : 0 < W κ θ := by
  have hs := sin_pos h0 hπ
  have hs1 : Real.sin θ ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)]
  have hR : 4 ≤ retOdds θ := by
    unfold retOdds
    rw [le_div_iff₀ (by positivity)]; nlinarith
  unfold W
  have : 0 < (2 + κ) ^ 2 * retOdds θ * (retOdds θ - 3) := by
    have : 0 < retOdds θ * (retOdds θ - 3) := by nlinarith
    have h2 : 0 < (2 + κ) ^ 2 := by positivity
    nlinarith
  linarith
