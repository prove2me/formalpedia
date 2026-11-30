-- Prove2me | solution 1 for tendsto_dirichletEigenvalue_image_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:24:32.451469+00:00
-- url     : https://prove2.me/submissions/1d11fa69-06b5-454f-bd91-eeb4644ef45f

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_8a.hex_b7.Thm_dirichletEigenvalue_ge_of_subset_closedBall

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Metric Filter Topology
theorem _root_.solution {F : ℂ → ℂ} (hF : DifferentiableAt ℂ F 0)
    {j : ℕ} (hj : 1 ≤ j) :
    Tendsto (fun r : ℝ => dirichletEigenvalue (F '' ball 0 r) j) (𝓝[>] 0) (𝓝 ⊤) := by
  obtain ⟨C₀, hC₀⟩ := (hF.isBigO_sub).bound
  set C : ℝ := max C₀ 1 with hCdef
  have hC : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hC₀
  -- `F(r𝔻) ⊆ closedBall (F 0) (C r)` for `0 < r < δ`
  have hsub : ∀ r, 0 < r → r < δ → F '' ball 0 r ⊆ closedBall (F 0) (C * r) := by
    rintro r hr hrδ _ ⟨z, hz, rfl⟩
    have hz' : dist z 0 < δ := lt_of_lt_of_le hz hrδ.le
    have h1 := hball hz'
    rw [sub_zero] at h1
    rw [mem_closedBall, dist_eq_norm]
    rw [mem_ball, dist_zero_right] at hz
    calc ‖F z - F 0‖ ≤ C₀ * ‖z‖ := h1
      _ ≤ C * ‖z‖ := by gcongr; exact le_max_left _ _
      _ ≤ C * r := by gcongr
  rw [ENNReal.tendsto_nhds_top_iff_nat]
  intro n
  have hε : (0 : ℝ) < 1 / (4 * C ^ 2 * (n + 1)) := by positivity
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < δ :=
    nhdsWithin_le_nhds (eventually_lt_nhds hδ)
  have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ^ 2 < 1 / (4 * C ^ 2 * (n + 1)) := by
    have : Tendsto (fun r : ℝ => r ^ 2) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_pow 2).tendsto (0 : ℝ)
    exact nhdsWithin_le_nhds (this.eventually (eventually_lt_nhds hε))
  filter_upwards [h1, h2, self_mem_nhdsWithin] with r hrδ hr2 hr0
  have hr0' : (0 : ℝ) < r := hr0
  have hlow := dirichletEigenvalue_ge_of_subset_closedBall (F '' ball 0 r) (F 0)
    (mul_pos hC hr0') (hsub r hr0' hrδ) hj
  refine lt_of_lt_of_le ?_ hlow
  have hn : ((n : ℕ) : ENNReal) = ENNReal.ofReal n := by simp
  rw [hn, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  have hpos : 0 < 4 * (C * r) ^ 2 := by positivity
  rw [lt_div_iff₀ hpos]
  have : 4 * C ^ 2 * (n + 1) * r ^ 2 < 1 := by
    rw [lt_div_iff₀ (by positivity)] at hr2
    linarith
  nlinarith [sq_nonneg (C * r)]
