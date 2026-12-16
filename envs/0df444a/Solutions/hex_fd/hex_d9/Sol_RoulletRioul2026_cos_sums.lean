-- Prove2me | solution 1 for RoulletRioul2026.cos_sums
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T17:34:46.017394+00:00
-- url     : https://prove2.me/submissions/e46155f0-53c9-4c8c-918b-d242e107fcf1

import Definitions.hex_35.hex_c9.Def_RoulletRioul2026_Defs
import Mathlib
namespace RoulletRioul2026

open Real Set Filter Topology

theorem _root_.solution (θ : ℝ) :
    ∑ j : ZMod 3, cos (2 * π * (j.val : ℝ) / 3 + θ) ^ 2 = 3 / 2 ∧
      ∑ j : ZMod 3, cos (2 * π * (j.val : ℝ) / 3 + θ) ^ 3 = 3 / 4 * cos (3 * θ) := by
  have k2 : ∑ j : ZMod 3, cos (2 * π * (j.val : ℝ) / 3 + θ) ^ 2 =
      cos (2 * π * ((0:ℕ):ℝ) / 3 + θ) ^ 2 + cos (2 * π * ((1:ℕ):ℝ) / 3 + θ) ^ 2 + cos (2 * π * ((2:ℕ):ℝ) / 3 + θ) ^ 2 :=
    Fin.sum_univ_three _
  have k3 : ∑ j : ZMod 3, cos (2 * π * (j.val : ℝ) / 3 + θ) ^ 3 =
      cos (2 * π * ((0:ℕ):ℝ) / 3 + θ) ^ 3 + cos (2 * π * ((1:ℕ):ℝ) / 3 + θ) ^ 3 + cos (2 * π * ((2:ℕ):ℝ) / 3 + θ) ^ 3 :=
    Fin.sum_univ_three _
  have hA : cos (2 * π * ((1:ℕ):ℝ) / 3 + θ) = -(1/2 * cos θ + Real.sqrt 3 / 2 * sin θ) := by
    rw [show 2 * π * ((1:ℕ):ℝ) / 3 + θ = π - (π/3 - θ) by push_cast; ring, Real.cos_pi_sub, Real.cos_sub,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
  have hB : cos (2 * π * ((2:ℕ):ℝ) / 3 + θ) = -(1/2 * cos θ - Real.sqrt 3 / 2 * sin θ) := by
    rw [show 2 * π * ((2:ℕ):ℝ) / 3 + θ = (π/3 + θ) + π by push_cast; ring, Real.cos_add_pi, Real.cos_add,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
  have h0 : cos (2 * π * ((0:ℕ):ℝ) / 3 + θ) = cos θ := by congr 1; push_cast; ring
  have hs : sin θ ^ 2 + cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [k2, k3, h0, hA, hB, Real.cos_three_mul]
  constructor
  · linear_combination (3/2 : ℝ) * hs + (sin θ ^ 2 / 2) * h3
  · linear_combination (-(3/4) * cos θ * sin θ ^ 2) * h3 - (9/4) * cos θ * hs

end RoulletRioul2026

