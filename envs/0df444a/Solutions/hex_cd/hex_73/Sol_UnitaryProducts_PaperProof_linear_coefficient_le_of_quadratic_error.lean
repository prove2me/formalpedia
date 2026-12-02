-- Prove2me | solution 1 for UnitaryProducts.PaperProof.linear_coefficient_le_of_quadratic_error
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:46:26.776182+00:00
-- url     : https://prove2.me/submissions/71186ff5-744d-48d5-a6ef-294a89f7c711

module
public import Definitions.hex_83.hex_e4.Def_UnitaryProducts_PaperProof_ExamplesPi
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set Filter
open scoped Topology
open UnitaryProducts UnitaryProducts.PaperProof
namespace UnitaryProducts.PaperProof
theorem _root_.solution {E : ℝ → ℝ} {ω c K a : ℝ}
    (hω : 0 < ω)
    (hlim : Tendsto (fun θ : ℝ ↦ E θ / (ω * |θ|)) (𝓝[≠] 0) (𝓝 a))
    (hbound : ∀ᶠ θ in 𝓝[≠] (0 : ℝ), E θ ≤ c * ω * |θ| + K * θ ^ 2) : a ≤ c := by
  have hzero : Tendsto (fun θ : ℝ ↦ |θ|) (𝓝[≠] 0) (𝓝 0) := by
    have h : Tendsto (fun θ : ℝ ↦ |θ|) (𝓝[≠] 0) (𝓝 |(0 : ℝ)|) :=
      (continuous_abs.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa only [abs_zero] using h
  have hright : Tendsto (fun θ : ℝ ↦ c + K / ω * |θ|) (𝓝[≠] 0) (𝓝 c) := by
    simpa only [mul_zero, add_zero] using (hzero.const_mul (K / ω)).const_add c
  apply le_of_tendsto_of_tendsto hlim hright
  filter_upwards [hbound, self_mem_nhdsWithin] with θ hb hθ
  have hne : θ ≠ 0 := hθ
  have habs : 0 < |θ| := abs_pos.mpr hne
  have he : (c * ω * |θ| + K * θ ^ 2) / (ω * |θ|) = c + K / ω * |θ| := by
    have hs : θ ^ 2 = |θ| ^ 2 := (sq_abs θ).symm
    rw [hs]
    field_simp [hω.ne', habs.ne']
  exact (div_le_div_of_nonneg_right hb (mul_pos hω habs).le).trans_eq he
end UnitaryProducts.PaperProof
