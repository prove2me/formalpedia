-- Prove2me | solution 1 for Besicovitch.lowerOneDensity_eventually_ball_measure_gt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:09:46.316554+00:00
-- url     : https://prove2.me/submissions/296713c1-751e-41ac-bd1b-e81a3637d9e1

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Definitions.hex_14.hex_41.Def_Besicovitch_Measure_DensityBasic

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
namespace Besicovitch
theorem _root_.solution {s : Set X} {x : X} {β : ℝ}
    (hβ : 0 ≤ β) (h : ENNReal.ofReal β < lowerOneDensity s x) :
    ∃ scale : ℝ, 0 < scale ∧ ∀ r : ℝ, 0 < r → r < scale →
      ENNReal.ofReal (2 * β * r) < μH[1] (s ∩ Metric.ball x r) := by
  have heventually : ∀ᶠ r in 𝓝[>] 0,
      ENNReal.ofReal β <
        μH[1] (s ∩ Metric.ball x r) / ENNReal.ofReal (2 * r) := by
    exact eventually_lt_of_lt_liminf h
  obtain ⟨neighborhood, hneighborhood, hsubset⟩ :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mp heventually
  obtain ⟨scale, hscale, hball⟩ := Metric.mem_nhds_iff.mp hneighborhood
  refine ⟨scale, hscale, fun r hr hrscale ↦ ?_⟩
  have hr_mem : r ∈ neighborhood ∩ Ioi (0 : ℝ) := by
    refine ⟨hball ?_, hr⟩
    simpa [Real.dist_eq, abs_of_pos hr] using hrscale
  have hratio := hsubset hr_mem
  change ENNReal.ofReal β <
    μH[1] (s ∩ Metric.ball x r) / ENNReal.ofReal (2 * r) at hratio
  have hden_pos : 0 < ENNReal.ofReal (2 * r) := ENNReal.ofReal_pos.2 (by positivity)
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl hden_pos.ne') (Or.inl ENNReal.ofReal_ne_top)]
    at hratio
  calc
    ENNReal.ofReal (2 * β * r) = ENNReal.ofReal (β * (2 * r)) := by ring_nf
    _ = ENNReal.ofReal β * ENNReal.ofReal (2 * r) := ENNReal.ofReal_mul hβ
    _ < _ := hratio
end Besicovitch
