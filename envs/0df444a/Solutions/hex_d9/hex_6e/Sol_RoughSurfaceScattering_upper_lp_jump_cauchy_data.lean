-- Prove2me | solution 1 for RoughSurfaceScattering.upper_lp_jump_cauchy_data
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T08:23:58.848406+00:00
-- url     : https://prove2.me/submissions/c5c9e733-a5b0-47be-aa54-cce34b75740a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_fa.hex_53.Thm_RoughSurfaceScattering_upper_double_layer_boundary_behaviour
import Theorems.hex_60.hex_3d.Thm_RoughSurfaceScattering_upper_single_layer_boundary_behaviour

open MeasureTheory Filter Topology
open RoughSurfaceScattering

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (a : ℝ) (ha : ∀ t, a < f t) :
    (a < finf f →
    (∀ φ ψ : ℝ → ℂ, IsBC1AlphaGam f α φ → IsBC0AlphaGam f α ψ →
      (∀ s : ℝ, Tendsto (fun x => doubleLayer f k a 1 φ x + singleLayer f k a 1 ψ x)
        (𝓝[Dplus f] (gpt f s))
        (𝓝 (doubleLayer f k a 1 φ (gpt f s) + singleLayer f k a 1 ψ (gpt f s) + φ s / 2))) ∧
      (∀ s : ℝ, Tendsto (fun x => doubleLayer f k a 1 φ x + singleLayer f k a 1 ψ x)
        (𝓝[Dminus f] (gpt f s))
        (𝓝 (doubleLayer f k a 1 φ (gpt f s) + singleLayer f k a 1 ψ (gpt f s) - φ s / 2))) ∧
      Continuous (fun t => doubleLayer f k a 1 φ (gpt f t) + singleLayer f k a 1 ψ (gpt f t)) ∧
      (∃ g : ℝ → (R2 →L[ℝ] ℂ), Continuous g ∧ ∀ s : ℝ,
        Tendsto (fun x => fderiv ℝ (fun y => doubleLayer f k a 1 φ y + singleLayer f k a 1 ψ y) x)
          (𝓝[Dplus f] (gpt f s)) (𝓝 (g s))) ∧
      (∀ h : ℝ, fsup f < h → ∃ C : ℝ, ∀ x ∈ Dplus f, x 1 ≤ h →
        ‖doubleLayer f k a 1 φ x + singleLayer f k a 1 ψ x‖ ≤ C ∧
        ‖fderiv ℝ (fun y => doubleLayer f k a 1 φ y + singleLayer f k a 1 ψ y) x‖ ≤ C))) := by
  intro hfin φ ψ hφ hψ
  obtain ⟨d1, d2, d3, d4, ⟨gd, hgd, d5⟩, d6⟩ :=
    upper_double_layer_boundary_behaviour f hf k hk α hα0 hα1 a ha hfin φ hφ
  obtain ⟨s1, s2, s3, s4, ⟨gs, hgs, s5⟩, s6⟩ :=
    upper_single_layer_boundary_behaviour f hf k hk α hα0 hα1 a ha hfin ψ hψ
  have hfd : ∀ x ∈ Dplus f,
      fderiv ℝ (fun y => doubleLayer f k a 1 φ y + singleLayer f k a 1 ψ y) x =
        fderiv ℝ (fun y => doubleLayer f k a 1 φ y) x +
          fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x := fun x hx =>
    fderiv_add (d4 x hx) (s4 x hx)
  refine ⟨fun s => ?_, fun s => ?_, d3.add s3, ⟨fun s => gd s + gs s, hgd.add hgs, fun s => ?_⟩,
    fun h hh => ?_⟩
  · have := (d1 s).add (s1 s)
    convert this using 2; ring
  · have := (d2 s).add (s2 s)
    convert this using 2; ring
  · refine ((d5 s).add (s5 s)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx using (hfd x hx).symm
  · obtain ⟨C1, hC1⟩ := d6 h hh
    obtain ⟨C2, hC2⟩ := s6 h hh
    refine ⟨C1 + C2, fun x hx hxh => ⟨?_, ?_⟩⟩
    · exact (norm_add_le _ _).trans (add_le_add (hC1 x hx hxh).1 (hC2 x hx hxh).1)
    · rw [hfd x hx]
      exact (norm_add_le _ _).trans (add_le_add (hC1 x hx hxh).2 (hC2 x hx hxh).2)
