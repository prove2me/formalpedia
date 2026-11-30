-- Prove2me | solution 1 for dirichletEigenvalue_eq_iInf_scale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:26:52.824687+00:00
-- url     : https://prove2.me/submissions/6be52341-1138-4a4a-8806-c0fbb64e20c9

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_a0.hex_2e.Thm_isOpen_image_of_injOn_ball
public import Theorems.hex_49.hex_de.Thm_image_mul_ball_subset
public import Theorems.hex_93.hex_7b.Thm_scale_image_eq
public import Theorems.hex_ad.hex_79.Thm_scale_image_mono
public import Theorems.hex_7d.hex_90.Thm_scale_image_subset
public import Theorems.hex_d2.hex_c9.Thm_dirichletEigenvalue_iUnion_directed


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Real Metric
theorem _root_.solution {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball 0 1))
    (hinj : Set.InjOn G (ball 0 1)) (j : ℕ) :
    dirichletEigenvalue (G '' ball 0 1) j =
      ⨅ s : Set.Ioo (0 : ℝ) 1, dirichletEigenvalue ((fun z => G (((s : ℝ) : ℂ) * z)) '' ball 0 1) j := by
  let ι := Set.Ioo (0 : ℝ) 1
  have : Nonempty ι := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  let Ωs : ι → Set ℂ := fun s => (fun z => G (((s : ℝ) : ℂ) * z)) '' ball 0 1
  have hopen_s : ∀ s : ι, IsOpen (Ωs s) := by
    intro s
    simp only [Ωs]
    rw [scale_image_eq]
    refine isOpen_image_of_injOn_ball hG hinj (image_mul_ball_subset s.2.1 s.2.2) ?_
    exact (Homeomorph.mulLeft₀ ((s : ℝ) : ℂ) (by exact_mod_cast s.2.1.ne')).isOpenMap _
      isOpen_ball
  have hdir : Directed (· ⊆ ·) Ωs := by
    intro s t
    exact ⟨max s t, scale_image_mono G s.2.1 (le_max_left s t : s ≤ max s t),
      scale_image_mono G t.2.1 (le_max_right s t : t ≤ max s t)⟩
  have hunion : (⋃ s, Ωs s) = G '' ball 0 1 := by
    apply le_antisymm
    · exact Set.iUnion_subset fun s => scale_image_subset G s.2.1 s.2.2
    · rintro _ ⟨z, hz, rfl⟩
      rw [mem_ball, dist_zero_right] at hz
      set s : ℝ := (‖z‖ + 1) / 2 with hsdef
      have hs0 : 0 < s := by positivity
      have hs1 : s < 1 := by rw [hsdef]; linarith
      refine Set.mem_iUnion.2 ⟨⟨s, hs0, hs1⟩, ?_⟩
      refine ⟨(1 / (s : ℂ)) * z, ?_, ?_⟩
      · rw [mem_ball, dist_zero_right, norm_mul, norm_div, norm_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hs0, div_mul_eq_mul_div, one_mul, div_lt_one hs0, hsdef]
        linarith
      · simp only
        congr 1
        have : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
        field_simp
  have hlim := dirichletEigenvalue_iUnion_directed Ωs hopen_s hdir j
  rw [hunion] at hlim
  exact hlim
