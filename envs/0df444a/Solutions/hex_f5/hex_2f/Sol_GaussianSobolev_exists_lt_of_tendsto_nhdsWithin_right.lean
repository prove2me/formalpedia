-- Prove2me | solution 1 for GaussianSobolev.exists_lt_of_tendsto_nhdsWithin_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:34:59.695763+00:00
-- url     : https://prove2.me/submissions/164c4b8c-2365-4cd4-8454-e5b2c2eec158

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution {f : ℝ → ℝ≥0∞} {b : ℝ≥0∞}
    (hf : Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) (hb : 0 < b) :
    ∃ ε : ℝ, 0 < ε ∧ f ε < b := by
  -- Use the Filter.Tendsto.eventually to get f x < b eventually
  have hev : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0), f x < b := by
    apply hf.eventually
    exact Iio_mem_nhds hb
  -- nhdsWithin 0 (Ioi 0) is the right filter
  rw [Filter.Eventually, mem_nhdsWithin] at hev
  obtain ⟨U, hU_open, h0U, hU_prop⟩ := hev
  -- U is open and contains 0, so contains some ball
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
  -- Take ε = δ/2
  use δ / 2, by linarith
  apply hU_prop
  constructor
  · apply hδ_ball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    rw [abs_of_pos (by linarith : δ / 2 > 0)]
    linarith
  · simp only [Set.mem_Ioi]; linarith
end GaussianSobolev
