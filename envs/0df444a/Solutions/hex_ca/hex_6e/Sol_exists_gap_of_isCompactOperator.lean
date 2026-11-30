-- Prove2me | solution 1 for exists_gap_of_isCompactOperator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:05:09.965047+00:00
-- url     : https://prove2.me/submissions/af1698f7-1bc1-4601-bdb8-699a77378cb7

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_e7.hex_61.Thm_norm_real_inv_norm_smul

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E]
theorem _root_.solution {U₀ : E →L[ℂ] E}
    (hC : IsCompactOperator ((U₀ - 1 : E →L[ℂ] E) : E → E)) {α : ℝ}
    (hα : exp (α * I) ≠ 1) (K₀ : Submodule ℂ E)
    (hK₀ : ∀ v, (U₀ - exp (α * I) • 1) v = 0 → v ∈ K₀) :
    ∃ η > 0, ∃ g > 0, ∀ φ : ℝ, |φ| ≤ η → ∀ x ∈ K₀ᗮ,
        g * ‖x‖ ≤ ‖(U₀ - exp ((α + φ : ℝ) * I) • 1) x‖ := by
  by_contra H
  push_neg at H
  have H' : ∀ n : ℕ, ∃ φ : ℝ, |φ| ≤ 1 / (n + 1) ∧ ∃ x ∈ K₀ᗮ,
      ‖(U₀ - exp ((α + φ : ℝ) * I) • 1) x‖ < 1 / (n + 1) * ‖x‖ := fun n =>
    H _ (by positivity) _ (by positivity)
  choose φ hφ x hxK hx using H'
  have hx0 : ∀ n, x n ≠ 0 := by
    intro n h
    have := hx n
    rw [h, map_zero, norm_zero, mul_zero] at this
    exact lt_irrefl _ this
  let u : ℕ → E := fun n => ((‖x n‖⁻¹ : ℝ) : ℂ) • x n
  have hun : ∀ n, ‖u n‖ = 1 := fun n => by
    show ‖((‖x n‖⁻¹ : ℝ) : ℂ) • x n‖ = 1
    exact norm_real_inv_norm_smul (hx0 n)
  have huK : ∀ n, u n ∈ K₀ᗮ := fun n => by
    show ((‖x n‖⁻¹ : ℝ) : ℂ) • x n ∈ K₀ᗮ
    exact K₀ᗮ.smul_mem _ (hxK n)
  let z : ℕ → ℂ := fun n => exp ((α + φ n : ℝ) * I)
  have hu_small : ∀ n, ‖(U₀ - z n • 1) (u n)‖ ≤ 1 / (n + 1) := by
    intro n
    have hxn : 0 < ‖x n‖ := norm_pos_iff.2 (hx0 n)
    have h1 : ‖(U₀ - z n • 1) (u n)‖ = ‖x n‖⁻¹ * ‖(U₀ - z n • 1) (x n)‖ := by
      simp only [u, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hxn)]
    rw [h1]
    calc ‖x n‖⁻¹ * ‖(U₀ - z n • 1) (x n)‖ ≤ ‖x n‖⁻¹ * (1 / (n + 1) * ‖x n‖) :=
          mul_le_mul_of_nonneg_left (hx n).le (inv_nonneg.2 hxn.le)
      _ = 1 / (n + 1) := by field_simp
  obtain ⟨S, hS, hCS⟩ := IsCompactOperator.image_closedBall_subset_compact
    (f := ((U₀ - 1 : E →L[ℂ] E) : E →ₗ[ℂ] E)) hC 1
  have hCu : ∀ n, (U₀ - 1) (u n) ∈ S := fun n =>
    hCS ⟨u n, by simp [hun n], rfl⟩
  obtain ⟨y, -, ψ, hψ, hy⟩ := hS.tendsto_subseq hCu
  have h1n : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hφ0 : Tendsto φ atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (hφ n)) h1n
  have hzlim : Tendsto z atTop (𝓝 (exp (α * I))) := by
    have hc : Continuous fun s : ℝ => exp ((α + s : ℝ) * I) := by fun_prop
    have h := (hc.tendsto 0).comp hφ0
    simpa [z, Function.comp_def] using h
  have hsmall : Tendsto (fun n => (U₀ - z n • 1) (u n)) atTop (𝓝 0) :=
    squeeze_zero_norm hu_small h1n
  have hμ : exp (α * I) - 1 ≠ 0 := sub_ne_zero.2 hα
  have hψt : Tendsto ψ atTop atTop := hψ.tendsto_atTop
  -- `(z - 1) u = (U₀ - 1) u - (U₀ - z) u`
  have hid : ∀ n, (z n - 1) • u n = (U₀ - 1) (u n) - (U₀ - z n • 1) (u n) := by
    intro n
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, sub_smul, one_smul]
    abel
  have hlim1 : Tendsto (fun n => (z (ψ n) - 1) • u (ψ n)) atTop (𝓝 y) := by
    have := hy.sub (hsmall.comp hψt)
    rw [sub_zero] at this
    refine this.congr fun n => ?_
    simp only [Function.comp_apply, hid]
  have hzψ : Tendsto (fun n => z (ψ n) - 1) atTop (𝓝 (exp (α * I) - 1)) :=
    (hzlim.comp hψt).sub_const 1
  have hlim2 : Tendsto (fun n => u (ψ n)) atTop (𝓝 ((exp (α * I) - 1)⁻¹ • y)) := by
    have h := (hzψ.inv₀ hμ).smul hlim1
    refine h.congr' ?_
    filter_upwards [hzψ.eventually_ne hμ] with n hn
    rw [smul_smul, inv_mul_cancel₀ hn, one_smul]
  set v := (exp (α * I) - 1)⁻¹ • y with hv
  have hvn : ‖v‖ = 1 := by
    have := (continuous_norm.tendsto v).comp hlim2
    simp only [Function.comp_def, hun] at this
    exact tendsto_nhds_unique this tendsto_const_nhds
  have hvK : v ∈ K₀ᗮ :=
    (Submodule.isClosed_orthogonal K₀).mem_of_tendsto hlim2 (Eventually.of_forall fun n => huK _)
  have hvker : v ∈ K₀ := by
    have h1 : Tendsto (fun n => (U₀ - z (ψ n) • 1) (u (ψ n))) atTop
        (𝓝 ((U₀ - exp (α * I) • 1) v)) := by
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.one_apply]
      exact ((U₀.continuous.tendsto v).comp hlim2).sub ((hzlim.comp hψt).smul hlim2)
    exact hK₀ v (tendsto_nhds_unique h1 (hsmall.comp hψt))
  have : v ∈ K₀ ⊓ K₀ᗮ := ⟨hvker, hvK⟩
  rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at this
  rw [this, norm_zero] at hvn
  exact zero_ne_one hvn
