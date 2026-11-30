-- Prove2me | solution 1 for bessel_wronskian_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:30:47.777396+00:00
-- url     : https://prove2.me/submissions/85079694-073a-4b30-ac4e-d91e56d5fb51

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter Topology
theorem _root_.solution {k : ℝ} {n : ℤ} {R : ℝ} {f f' g g' : ℝ → ℂ}
    (hf : IsBesselSol k n R f f') (hg : IsBesselSol k n R g g') {M : ℝ}
    (hfM : ∀ ρ ∈ Ioo 0 R, ‖f ρ‖ ≤ M ∧ ‖f' ρ‖ ≤ M) (hgM : ∀ ρ ∈ Ioo 0 R, ‖g ρ‖ ≤ M ∧ ‖g' ρ‖ ≤ M) :
    ∀ ρ ∈ Ioo 0 R, f ρ * g' ρ - f' ρ * g ρ = 0 := by
  set W : ℝ → ℂ := fun ρ => (ρ : ℂ) * (f ρ * g' ρ - f' ρ * g ρ) with hW
  have hWd : ∀ ρ ∈ Ioo 0 R, HasDerivAt W 0 ρ := by
    intro ρ hρ
    obtain ⟨h1, h2⟩ := hf ρ hρ
    obtain ⟨h3, h4⟩ := hg ρ hρ
    have hρ0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.1.ne'
    have := ((hasDerivAt_id ρ).ofReal_comp).mul ((h1.mul h4).sub (h2.mul h3))
    refine this.congr_deriv ?_
    simp only [id, Complex.ofReal_one, Pi.sub_apply, Pi.mul_apply]
    field_simp
    ring
  have hconst : ∀ ρ ∈ Ioo 0 R, ∀ σ ∈ Ioo 0 R, W ρ = W σ := by
    intro ρ hρ σ hσ
    refine (convex_Ioo 0 R).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun x hx => (hWd x hx).differentiableAt.differentiableWithinAt) (fun x hx => ?_) hρ hσ
    rw [fderivWithin_of_isOpen isOpen_Ioo hx, (hWd x hx).hasFDerivAt.fderiv]
    ext; simp
  intro ρ hρ
  have hρ0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.1.ne'
  suffices W ρ = 0 by simpa [hW, hρ0] using this
  have hbound : ∀ σ ∈ Ioo 0 R, ‖W σ‖ ≤ σ * (2 * M ^ 2) := by
    intro σ hσ
    obtain ⟨a1, a2⟩ := hfM σ hσ
    obtain ⟨b1, b2⟩ := hgM σ hσ
    have hM : 0 ≤ M := (norm_nonneg _).trans a1
    simp only [hW, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ.1]
    refine mul_le_mul_of_nonneg_left ?_ hσ.1.le
    calc ‖f σ * g' σ - f' σ * g σ‖ ≤ ‖f σ‖ * ‖g' σ‖ + ‖f' σ‖ * ‖g σ‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ M * M + M * M := by gcongr
      _ = 2 * M ^ 2 := by ring
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  set σ := min (R / 2) (ε / (2 * M ^ 2 + 1)) with hσdef
  have hR : 0 < R := hρ.1.trans hρ.2
  have hσ : σ ∈ Ioo 0 R := ⟨lt_min (by linarith) (by positivity),
    (min_le_left _ _).trans_lt (by linarith)⟩
  rw [hconst ρ hρ σ hσ, zero_add]
  refine (hbound σ hσ).trans ?_
  have h1 : σ ≤ ε / (2 * M ^ 2 + 1) := min_le_right _ _
  have h2 : σ * (2 * M ^ 2) ≤ σ * (2 * M ^ 2 + 1) := by nlinarith [hσ.1]
  calc σ * (2 * M ^ 2) ≤ σ * (2 * M ^ 2 + 1) := h2
    _ ≤ ε / (2 * M ^ 2 + 1) * (2 * M ^ 2 + 1) := by gcongr
    _ = ε := by field_simp
