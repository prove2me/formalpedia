-- Prove2me | solution 1 for UnitaryProducts.exists_local_osc_of_regulated
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:12:35.321435+00:00
-- url     : https://prove2.me/submissions/db533561-a678-469f-85ff-3f859539d7c2

module
public import Definitions.hex_3b.hex_08.Def_UnitaryProducts_Approximation_LevelPartitions
public import Definitions.hex_65.hex_55.Def_UnitaryProducts_Comparison_DiscreteAdiabatic
public import Definitions.hex_9b.hex_90.Def_UnitaryProducts_Corrector_PowerSeries
public import Definitions.hex_4c.hex_8a.Def_UnitaryProducts_Evolution_Regulated

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Filter MeasureTheory
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {H : ℝ → 𝕄} {T : ℝ} (hH : Regulated H 0 T) {ε : ℝ}
    (hε : 0 < ε) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∃ δ > 0, (t < T → ∀ x ∈ Ioo t (t + δ), ∀ y ∈ Ioo t (t + δ), ‖H x - H y‖ ≤ ε) ∧
      (0 < t → ∀ x ∈ Ioo (t - δ) t, ∀ y ∈ Ioo (t - δ) t, ‖H x - H y‖ ≤ ε) := by
  have hε2 : 0 < ε / 2 := half_pos hε
  have hclose : ∀ (L : 𝕄) (x y : ℝ), dist (H x) L < ε / 2 → dist (H y) L < ε / 2 →
      ‖H x - H y‖ ≤ ε := fun L x y hx hy ↦ by
    rw [← dist_eq_norm]; linarith [dist_triangle_right (H x) (H y) L]
  obtain ⟨δ₁, hδ₁, hR⟩ : ∃ δ > 0,
      t < T → ∀ x ∈ Ioo t (t + δ), ∀ y ∈ Ioo t (t + δ), ‖H x - H y‖ ≤ ε := by
    by_cases htT : t < T
    · obtain ⟨L, hL⟩ := hH.1 t ⟨ht.1, htT⟩
      obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
        (hL (Metric.ball_mem_nhds L hε2))
      refine ⟨u - t, sub_pos.mpr hu, fun _ x hx y hy ↦ hclose L x y ?_ ?_⟩
      exacts [hsub (by simpa using hx), hsub (by simpa using hy)]
    · exact ⟨1, one_pos, fun h ↦ absurd h htT⟩
  obtain ⟨δ₂, hδ₂, hL⟩ : ∃ δ > 0,
      0 < t → ∀ x ∈ Ioo (t - δ) t, ∀ y ∈ Ioo (t - δ) t, ‖H x - H y‖ ≤ ε := by
    by_cases ht0 : 0 < t
    · obtain ⟨L, hL⟩ := hH.2 t ⟨ht0, ht.2⟩
      obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
        (hL (Metric.ball_mem_nhds L hε2))
      refine ⟨t - l, sub_pos.mpr hl, fun _ x hx y hy ↦ hclose L x y ?_ ?_⟩
      exacts [hsub (by simpa using hx), hsub (by simpa using hy)]
    · exact ⟨1, one_pos, fun h ↦ absurd h ht0⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun h x hx y hy ↦ hR h x ?_ y ?_,
    fun h x hx y hy ↦ hL h x ?_ y ?_⟩
  · exact ⟨hx.1, hx.2.trans_le (by linarith [min_le_left δ₁ δ₂])⟩
  · exact ⟨hy.1, hy.2.trans_le (by linarith [min_le_left δ₁ δ₂])⟩
  · exact ⟨lt_of_le_of_lt (by linarith [min_le_right δ₁ δ₂]) hx.1, hx.2⟩
  · exact ⟨lt_of_le_of_lt (by linarith [min_le_right δ₁ δ₂]) hy.1, hy.2⟩
end UnitaryProducts
