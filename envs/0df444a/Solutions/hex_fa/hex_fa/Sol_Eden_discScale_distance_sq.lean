-- Prove2me | solution 1 for Eden.discScale_distance_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:38:08.802801+00:00
-- url     : https://prove2.me/submissions/69821d6e-ec7e-41a5-8cf5-fdac280d3a9d

import Definitions.hex_df.hex_a5.Def_Eden_InvariantSets
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Definitions.hex_d1.hex_f2.Def_Eden_AttractorDistance
import Theorems.hex_43.hex_df.Thm_Eden_amplitudeSq_at_zero
import Theorems.hex_38.hex_66.Thm_Eden_amplitudeSq_zero_time
import Theorems.hex_91.hex_f6.Thm_Eden_evolution_zero_time
import Theorems.hex_35.hex_2d.Thm_Eden_planarAmplitude_zero_time
import Theorems.hex_43.hex_fa.Thm_Eden_planarX_origin
import Theorems.hex_30.hex_89.Thm_Eden_planarX_zero_time
import Theorems.hex_67.hex_15.Thm_Eden_planarY_origin
import Theorems.hex_b6.hex_92.Thm_Eden_planarY_zero_time
import Theorems.hex_16.hex_48.Thm_Eden_radialDiscriminant_at_two
import Theorems.hex_d7.hex_12.Thm_Eden_radialDiscriminant_at_zero
import Theorems.hex_2c.hex_e1.Thm_Eden_radialDiscriminant_zero_time
import Theorems.hex_4f.hex_a4.Thm_Eden_squaredRadiusEvolution_at_one
import Theorems.hex_3f.hex_44.Thm_Eden_squaredRadiusEvolution_at_two
import Theorems.hex_0a.hex_3b.Thm_Eden_squaredRadiusEvolution_at_zero
import Theorems.hex_d0.hex_b4.Thm_Eden_squaredRadiusEvolution_zero_time
attribute [local simp] Eden.amplitudeSq_at_zero
attribute [local simp] Eden.amplitudeSq_zero_time
attribute [local simp] Eden.evolution_zero_time
attribute [local simp] Eden.planarAmplitude_zero_time
attribute [local simp] Eden.planarX_origin
attribute [local simp] Eden.planarX_zero_time
attribute [local simp] Eden.planarY_origin
attribute [local simp] Eden.planarY_zero_time
attribute [local simp] Eden.radialDiscriminant_at_two
attribute [local simp] Eden.radialDiscriminant_at_zero
attribute [local simp] Eden.radialDiscriminant_zero_time
attribute [local simp] Eden.squaredRadiusEvolution_at_one
attribute [local simp] Eden.squaredRadiusEvolution_at_two
attribute [local simp] Eden.squaredRadiusEvolution_at_zero
attribute [local simp] Eden.squaredRadiusEvolution_zero_time



set_option autoImplicit true
noncomputable section
open Eden
namespace Eden
theorem _root_.solution (x y : ℝ) :
    (x - discScale (Real.sqrt (x ^ 2 + y ^ 2)) * x) ^ 2 +
      (y - discScale (Real.sqrt (x ^ 2 + y ^ 2)) * y) ^ 2 =
      max (Real.sqrt (x ^ 2 + y ^ 2) - Real.sqrt 2) 0 ^ 2 := by
  have hs : 0 ≤ x ^ 2 + y ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsq := Real.sq_sqrt hs
  have han := Real.sqrt_nonneg (2 : ℝ)
  by_cases h : Real.sqrt (x ^ 2 + y ^ 2) ≤ Real.sqrt 2
  · simp [discScale, h]
  · have hp : 0 < Real.sqrt (x ^ 2 + y ^ 2) := by
      have := lt_of_not_ge h
      linarith
    rw [max_eq_left (by linarith : 0 ≤ Real.sqrt (x ^ 2 + y ^ 2) - Real.sqrt 2)]
    simp only [discScale, if_neg h]
    calc
      _ = (1 - Real.sqrt 2 / Real.sqrt (x ^ 2 + y ^ 2)) ^ 2 * (x ^ 2 + y ^ 2) := by ring
      _ = (Real.sqrt (x ^ 2 + y ^ 2) - Real.sqrt 2) ^ 2 := by
        conv_lhs => arg 2; rw [← hsq]
        field_simp
end Eden
