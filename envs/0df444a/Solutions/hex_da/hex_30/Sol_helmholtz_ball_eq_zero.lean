-- Prove2me | solution 1 for helmholtz_ball_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:44:19.269036+00:00
-- url     : https://prove2.me/submissions/9943251e-8cf2-4a2b-85ad-e89889325b54

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn
public import Theorems.hex_7b.hex_7e.Thm_fbWave_exists_ne_zero
public import Theorems.hex_18.hex_d6.Thm_angCoeff_eq_smul_fbWave
public import Theorems.hex_9b.hex_82.Thm_angCoeff_eq_cf
public import Theorems.hex_d5.hex_f2.Thm_norm_le_tsum_of_cf

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {k : ℝ} (hk : k ≠ 0) {u : ℂ → ℂ} {δ ε : ℝ} (hε : 0 < ε)
    (hu : IsHelmholtzOn k u (ball 0 δ)) (hz : ∀ z ∈ ball (0 : ℂ) ε, u z = 0) :
    ∀ z ∈ ball (0 : ℂ) δ, u z = 0 := by
  intro z hzδ
  by_cases hzε : z ∈ ball (0 : ℂ) ε
  · exact hz z hzε
  have hδ : 0 < δ := (norm_nonneg z).trans_lt (by simpa using hzδ)
  set ε' := min ε δ with hε'
  have hε'0 : 0 < ε' := lt_min hε hδ
  -- all angular coefficients vanish on `(0, δ)`
  have hcoef : ∀ (n : ℤ), ∀ ρ ∈ Ioo 0 δ, angCoeff u n ρ = 0 := by
    intro n ρ hρ
    obtain ⟨c, hc⟩ := angCoeff_eq_smul_fbWave hk hu n hδ
    obtain ⟨ρ₀, hρ₀, hne⟩ := fbWave_exists_ne_zero hk n hε'0
    have h0 : angCoeff u n ρ₀ = 0 := by
      unfold angCoeff
      have : ∀ θ : ℝ, cexp (-(n * θ * I)) * u (ρ₀ * cexp (θ * I)) = 0 := fun θ => by
        rw [hz, mul_zero]
        simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos hρ₀.1,
          hρ₀.2.trans_le (min_le_left _ _)]
      simp [this]
    have hc0 : c = 0 := by
      have := hc ρ₀ ⟨hρ₀.1, hρ₀.2.trans_le (min_le_right _ _)⟩
      rw [h0] at this
      exact (mul_eq_zero.1 this.symm).resolve_right hne
    rw [hc ρ hρ, hc0, zero_mul]
  -- hence `u` vanishes on the circle through `z`
  set ρ := ‖z‖ with hρdef
  have hρ : ρ ∈ Ioo 0 δ := by
    refine ⟨?_, by simpa using hzδ⟩
    rcases (norm_nonneg z).lt_or_eq with h | h
    · exact h
    · exact absurd (by simp [← h, hε] : z ∈ ball (0 : ℂ) ε) hzε
  set Φ : ℂ → ℂ := fun w => u (ρ * w)
  have hΦ : ContinuousOn Φ (sphere 0 1) := by
    refine hu.1.continuousOn.comp (continuousOn_const.mul continuousOn_id) fun w hw => ?_
    simp only [mem_sphere_iff_norm, sub_zero] at hw
    simp [hw, abs_of_pos hρ.1, hρ.2]
  have hcf : ∀ m : ℤ, cf (fun θ : ℝ => Φ (cexp (θ * I))) m =
      if 0 < m.natAbs then (0 : ℤ → ℂ) m else 0 := by
    intro m
    rw [← angCoeff_eq_cf, hcoef m ρ hρ]
    simp
  have hle := norm_le_tsum_of_cf hΦ (N := 0) (b := 0) (by simp) hcf (arg z)
  simp only [Pi.zero_apply, norm_zero, ite_self, tsum_zero, norm_le_zero_iff] at hle
  have : (ρ : ℂ) * cexp (arg z * I) = z := by
    rw [hρdef]; exact Complex.norm_mul_exp_arg_mul_I z
  simpa [Φ, this] using hle
