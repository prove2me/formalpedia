-- Prove2me | solution 1 for dirichletEigenvalue_image_ball_strictAntiOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:22:32.61522+00:00
-- url     : https://prove2.me/submissions/51448167-603c-4557-9d1b-f85176ea9b7a

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_2c.hex_90.Thm_dirichletEigenvalue_anti
public import Theorems.hex_bc.hex_db.Thm_isOpen_image_of_injOn
public import Theorems.hex_27.hex_4f.Thm_dirichletEigenvalue_lt_top
public import Theorems.hex_91.hex_db.Thm_dirichletEigenvalue_pos
public import Theorems.hex_e4.hex_79.Thm_dirichletEigenvalue_le_homothety

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Metric Filter Topology Complex
theorem _root_.solution (F : ℂ → ℂ) (U : Set ℂ)
    (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U) (hinj : InjOn F U)
    {j : ℕ} (hj : 1 ≤ j) :
    StrictAntiOn (fun r : ℝ => dirichletEigenvalue (F '' ball 0 r) j) (Ioc 0 1) := by
  intro a ha b hb hab
  simp only
  have hball1 : ball (0 : ℂ) 1 ⊆ U := ball_subset_closedBall.trans hDU
  have hpc : IsPreconnected (ball (0 : ℂ) 1) := (convex_ball _ _).isPreconnected
  have hopen : ∀ ρ : ℝ, ρ ≤ 1 → IsOpen (F '' ball 0 ρ) := fun ρ hρ =>
    isOpen_image_of_injOn isOpen_ball hpc
      (hF.mono hball1) (hinj.mono hball1) (ball_subset_ball hρ) isOpen_ball
  have haU : closedBall (0 : ℂ) a ⊆ U :=
    (closedBall_subset_ball (hab.trans_le hb.2)).trans hball1
  set K := F '' closedBall 0 a with hKdef
  have hKc : IsCompact K := (isCompact_closedBall 0 a).image_of_continuousOn
    (hF.continuousOn.mono haU)
  have hKb : K ⊆ F '' ball 0 b := image_mono (closedBall_subset_ball hab)
  obtain ⟨δ, hδ, hδK⟩ := hKc.exists_thickening_subset_open (hopen b hb.2) hKb
  set p := F 0
  obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall p
  set D := |R| + 1 with hD
  have hD0 : 0 < D := by positivity
  have hKD : ∀ w ∈ K, ‖w - p‖ ≤ D := fun w hw => by
    have := hR hw; rw [mem_closedBall, dist_eq_norm] at this
    linarith [le_abs_self R]
  set c : ℝ := D / (D + δ / 2) with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c < 1 := by rw [hc, div_lt_one (by positivity)]; linarith
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
  have hsub : F '' ball 0 a ⊆ (fun w => p + (c : ℂ) * (w - p)) '' (F '' ball 0 b) := by
    intro w hw
    have hwK : w ∈ K := image_mono ball_subset_closedBall hw
    refine ⟨p + (c : ℂ)⁻¹ * (w - p), hδK ?_, by simp [hcC]⟩
    rw [mem_thickening_iff]
    refine ⟨w, hwK, ?_⟩
    have he : p + (c : ℂ)⁻¹ * (w - p) - w = ((c⁻¹ - 1 : ℝ) : ℂ) * (w - p) := by
      push_cast; ring
    have hci : c⁻¹ - 1 = δ / 2 / D := by
      rw [hc, inv_div]; field_simp; ring
    rw [dist_eq_norm, he, norm_mul, Complex.norm_real, hci,
      Real.norm_of_nonneg (by positivity)]
    calc δ / 2 / D * ‖w - p‖ ≤ δ / 2 / D * D := by gcongr; exact hKD w hwK
      _ = δ / 2 := by field_simp
      _ < δ := by linarith
  have hpos : 0 < dirichletEigenvalue (F '' ball 0 a) j :=
    dirichletEigenvalue_pos _ (hKc.isBounded.subset (image_mono ball_subset_closedBall)) hj
  have hfin : dirichletEigenvalue (F '' ball 0 a) j < ⊤ :=
    dirichletEigenvalue_lt_top (hopen a (hab.trans_le hb.2).le) ⟨F 0, 0, mem_ball_self ha.1, rfl⟩ j
  calc dirichletEigenvalue (F '' ball 0 b) j
      ≤ ENNReal.ofReal (c ^ 2) *
          dirichletEigenvalue ((fun w => p + (c : ℂ) * (w - p)) '' (F '' ball 0 b)) j :=
        dirichletEigenvalue_le_homothety (hopen b hb.2) p hc0 j
    _ ≤ ENNReal.ofReal (c ^ 2) * dirichletEigenvalue (F '' ball 0 a) j := by
        gcongr; exact dirichletEigenvalue_anti hsub j
    _ < dirichletEigenvalue (F '' ball 0 a) j := by
        have hc2 : ENNReal.ofReal (c ^ 2) < 1 := by
          rw [ENNReal.ofReal_lt_one]; nlinarith
        calc _ < 1 * dirichletEigenvalue (F '' ball 0 a) j := ENNReal.mul_lt_mul_left hpos.ne' hfin.ne hc2
            _ = _ := one_mul _
