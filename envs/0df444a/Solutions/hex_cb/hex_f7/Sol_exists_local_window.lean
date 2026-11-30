-- Prove2me | solution 1 for exists_local_window
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:18:16.442906+00:00
-- url     : https://prove2.me/submissions/61426f29-a953-4e43-8060-17db55239891

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_ca.hex_6e.Thm_exists_gap_of_isCompactOperator
public import Theorems.hex_60.hex_d1.Thm_exists_coercive_of_finiteDimensional
public import Theorems.hex_44.hex_fb.Thm_norm_exp_mul_I_sub_sq
public import Theorems.hex_53.hex_f7.Thm_norm_ge_of_gap
public import Theorems.hex_99.hex_1a.Thm_norm_ge_of_first_order

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem _root_.solution {U : ℝ → E →L[ℂ] E} {t₀ : ℝ} {L₀ : E →L[ℂ] E} {α : ℝ}
    (hd : HasDerivAt U (I • (U t₀ * L₀)) t₀) (hU₀ : U t₀ ∈ unitary (E →L[ℂ] E))
    (hC : IsCompactOperator ((U t₀ - 1 : E →L[ℂ] E) : E → E)) (hα : exp (α * I) ≠ 1)
    (hL : ∀ v : E, v ≠ 0 → 0 < RCLike.re ⟪v, L₀ v⟫_ℂ)
    (K₀ : Submodule ℂ E) [FiniteDimensional ℂ K₀]
    (hK₀ : ∀ v, v ∈ K₀ ↔ (U t₀ - exp (α * I) • 1) v = 0) {h₀ : ℝ} (hh₀ : 0 < h₀) :
    ∃ δ > 0, δ ≤ 1 ∧ ∃ h > 0, h ≤ h₀ ∧ ∃ c > 0,
      (∀ t ∈ Icc (t₀ - h) (t₀ + h), ∀ x, c * ‖x‖ ≤ ‖(U t - exp ((α + δ : ℝ) * I) • 1) x‖) ∧
      (∀ θ ∈ Icc α (α + δ), ∀ x, c * ‖x‖ ≤ ‖(U (t₀ - h) - exp ((θ : ℂ) * I) • 1) x‖) ∧
      (∀ θ ∈ Icc (α - δ) α, ∀ x, c * ‖x‖ ≤ ‖(U (t₀ + h) - exp ((θ : ℂ) * I) • 1) x‖) := by
  set e : ℂ := exp (α * I) with he_def
  have he : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I α
  have heig : ∀ k ∈ K₀, U t₀ k = e • k := by
    intro k hk
    have := (hK₀ k).1 hk
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, sub_eq_zero] at this
    exact this
  obtain ⟨η, hη, g, hg, hgap⟩ :=
    exists_gap_of_isCompactOperator hC hα K₀ (fun v hv => (hK₀ v).2 hv)
  obtain ⟨lam, hlam, hpos⟩ := exists_coercive_of_finiteDimensional K₀ hL
  set Λ : ℝ := ‖L₀‖ with hΛ
  have hΛ0 : 0 ≤ Λ := norm_nonneg _
  set ρ : ℝ := lam / 4 with hρ
  have hρ0 : 0 < ρ := by positivity
  set δ : ℝ := min η 1 with hδ
  have hδ0 : 0 < δ := lt_min hη one_pos
  have hδη : δ ≤ η := min_le_left _ _
  have hδ1 : δ ≤ 1 := min_le_right _ _
  set w : ℂ := exp ((α + δ : ℝ) * I) with hw
  have hew : 0 < ‖e - w‖ := by
    have h1 := norm_exp_mul_I_sub_sq α (α + δ)
    have h2 : Real.cos (α - (α + δ)) < 1 := by
      rw [show α - (α + δ) = -δ by ring, Real.cos_neg, ← Real.cos_zero]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_gt_three]) hδ0
    have : 0 < ‖e - w‖ ^ 2 := by rw [he_def, hw, h1]; linarith
    nlinarith [norm_nonneg (e - w)]
  set m₀ : ℝ := min ‖e - w‖ g with hm₀
  have hm₀ : 0 < m₀ := lt_min hew hg
  have hzero : ∀ x, m₀ * ‖x‖ ≤ ‖(U t₀ - w • 1) x‖ := by
    have := hgap δ (by rw [abs_of_pos hδ0]; exact hδη)
    exact norm_ge_of_gap hU₀ he K₀ heig hg.le this
  -- continuity and first-order expansion at `t₀`
  obtain ⟨h₂, hh₂, hcont⟩ := Metric.continuousAt_iff.1 hd.continuousAt (m₀ / 2) (by positivity)
  obtain ⟨h₁, hh₁, hlo⟩ := Metric.eventually_nhds_iff.1
    ((hasDerivAt_iff_isLittleO.1 hd).def hρ0)
  set hs : ℝ := g * lam / (4 * (lam + Λ) * (Λ + ρ)) with hhs
  have hs0 : 0 < hs := by positivity
  set h : ℝ := min (min h₀ (h₁ / 2)) (min (h₂ / 2) hs) with hh
  have hh0 : 0 < h := lt_min (lt_min hh₀ (by positivity)) (lt_min (by positivity) hs0)
  have hhh₀ : h ≤ h₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hhh₁ : h < h₁ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _))
    (by linarith)
  have hhh₂ : h < h₂ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _))
    (by linarith)
  have hhhs : h ≤ hs := (min_le_right _ _).trans (min_le_right _ _)
  have hhs' : h * (lam + Λ) * (Λ + ρ) ≤ g * lam / 4 := by
    have hpos' : 0 < 4 * (lam + Λ) * (Λ + ρ) := by positivity
    have := mul_le_mul_of_nonneg_right hhhs hpos'.le
    rw [hhs, div_mul_cancel₀ _ hpos'.ne'] at this
    linear_combination (1 / 4 : ℝ) * this
  set cB : ℝ := h * g * lam / (2 * (g + h * (lam + Λ))) with hcB
  have hcB0 : 0 < cB := by positivity
  set c : ℝ := min (m₀ / 2) cB with hc
  have hc0 : 0 < c := lt_min (by positivity) hcB0
  -- the remainder estimate at `t₀ + σ h`
  have hrem : ∀ σ : ℝ, σ ^ 2 = 1 →
      ‖U (t₀ + σ * h) - U t₀ - ((σ * h : ℝ) : ℂ) • (I • (U t₀ * L₀))‖ ≤ h * ρ := by
    intro σ hσ
    have hσ1 : |σ| = 1 := by
      have : |σ| ^ 2 = 1 := by rw [sq_abs, hσ]
      nlinarith [abs_nonneg σ]
    have hdist : dist (t₀ + σ * h) t₀ < h₁ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_mul, hσ1, one_mul, abs_of_pos hh0]
      exact hhh₁
    have := hlo hdist
    rw [add_sub_cancel_left, RCLike.real_smul_eq_coe_smul (K := ℂ), Real.norm_eq_abs, abs_mul,
      hσ1, one_mul, abs_of_pos hh0] at this
    exact this.trans_eq (mul_comm _ _)
  -- the first-order bound for `θ = α + φ`
  have hfirst : ∀ σ : ℝ, σ ^ 2 = 1 → ∀ φ : ℝ, |φ| ≤ δ → σ * Real.sin φ ≤ 0 → ∀ x,
      cB * ‖x‖ ≤ ‖(U (t₀ + σ * h) - exp (((α + φ : ℝ) : ℂ) * I) • 1) x‖ := by
    intro σ hσ φ hφ hsin x
    have hsplit : exp (((α + φ : ℝ) : ℂ) * I) = e * exp ((φ : ℂ) * I) := by
      rw [he_def, ← Complex.exp_add]; push_cast; ring_nf
    have hgap' : ∀ x ∈ K₀ᗮ, g * ‖x‖ ≤ ‖(U t₀ - (e * exp ((φ : ℂ) * I)) • 1) x‖ := by
      rw [← hsplit]; exact hgap φ (hφ.trans hδη)
    rw [hsplit]
    exact norm_ge_of_first_order hU₀ he K₀ heig hσ
      (by rw [Complex.exp_ofReal_mul_I_im]; exact hsin) (hrem σ hσ) hpos le_rfl hh0.le hg hlam
      hρ0.le le_rfl hhs' hgap' x
  refine ⟨δ, hδ0, hδ1, h, hh0, hhh₀, c, hc0, ?_, ?_, ?_⟩
  · intro t ht x
    have hdist : dist t t₀ < h₂ := by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) hhh₂
    have hU : ‖U t - U t₀‖ ≤ m₀ / 2 := by
      have := hcont hdist
      rw [dist_eq_norm] at this
      exact this.le
    have hsplit : (U t - w • 1) x = (U t₀ - w • 1) x + (U t - U t₀) x := by
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.one_apply]
      abel
    have h3 : ‖(U t₀ - w • 1) x‖ - ‖(U t - U t₀) x‖ ≤ ‖(U t - w • 1) x‖ := by
      have := norm_sub_norm_le ((U t₀ - w • 1) x) (-(U t - U t₀) x)
      rwa [norm_neg, sub_neg_eq_add, ← hsplit] at this
    have h4 : ‖(U t - U t₀) x‖ ≤ m₀ / 2 * ‖x‖ :=
      ((U t - U t₀).le_opNorm _).trans (mul_le_mul_of_nonneg_right hU (norm_nonneg _))
    have h5 : c * ‖x‖ ≤ m₀ / 2 * ‖x‖ :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
    linarith [hzero x]
  · intro θ hθ x
    have h1 := hfirst (-1) (by norm_num) (θ - α)
      (by rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2])
      (by
        have : 0 ≤ Real.sin (θ - α) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1])
          (by linarith [hθ.2, Real.pi_gt_three])
        linarith) x
    rw [show t₀ + -1 * h = t₀ - h by ring, show α + (θ - α) = θ by ring] at h1
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans h1
  · intro θ hθ x
    have h1 := hfirst 1 (by norm_num) (θ - α)
      (by rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2])
      (by
        have : 0 ≤ Real.sin (-(θ - α)) := Real.sin_nonneg_of_nonneg_of_le_pi
          (by linarith [hθ.2]) (by linarith [hθ.1, Real.pi_gt_three])
        rw [Real.sin_neg] at this
        linarith) x
    rw [show t₀ + 1 * h = t₀ + h by ring, show α + (θ - α) = θ by ring] at h1
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans h1
