-- Prove2me | solution 1 for CVQKD.Amplitude.finiteReducing_inverse
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:18.275553+00:00
-- url     : https://prove2.me/submissions/682b589e-522c-4560-b373-9134983eb8a1

import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

noncomputable section

/-! Finite reducing-subspace reconstruction. No inverse is taken on the
ambient Hilbert space; coefficients are complex and vectors are not normalized. -/
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
open MeasureTheory Filter ContinuousLinearMap
open CVQKD
variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [MeasurableSpace X] {μ : Measure X}
omit [CompleteSpace H]

theorem solution (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (τ : H →L[ℂ] H) {c : ℝ} (hc : 0 < c)
    (hcomm : τ ∘L S.starProjection = S.starProjection ∘L τ)
    (hdom : S.starProjection ≤ c • τ) {ψ : H} (hψ : ψ ∈ S) :
    ∃ h : H, h ∈ S ∧ τ h = ψ ∧ ‖h‖ ≤ c * ‖ψ‖ ∧
      (inner ℂ h (τ h)).re ≤ c * ‖ψ‖ ^ 2 := by
  have hlo (x : H) (hx : x ∈ S) : ‖x‖ ^ 2 ≤ c * (inner ℂ x (τ x)).re := by
    have h := ((ContinuousLinearMap.le_def _ _).mp hdom).re_inner_nonneg_right x
    have hp : S.starProjection x = x := S.starProjection_eq_self_iff.mpr hx
    change 0 ≤ (inner ℂ x (c • τ x - S.starProjection x)).re at h
    rw [hp, inner_sub_right, Complex.sub_re,
      RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right] at h
    change 0 ≤ ((c : ℂ) * inner ℂ x (τ x)).re - (inner ℂ x x).re at h
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
    have hxnorm : (inner ℂ x x).re = ‖x‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
    simpa only [hxnorm, sub_nonneg] using h
  have hmem (x : H) (hx : x ∈ S) : τ x ∈ S := by
    apply S.starProjection_eq_self_iff.mp
    have h := congrArg (fun L : H →L[ℂ] H => L x) hcomm
    simpa only [comp_apply, S.starProjection_eq_self_iff.mpr hx] using h.symm
  let T : S →ₗ[ℂ] S := τ.toLinearMap.restrict hmem
  have hinj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    have hz : τ (x : H) = 0 := congrArg Subtype.val (show T x = 0 from hx)
    have h := hlo x x.property
    rw [hz, inner_zero_right, Complex.zero_re, mul_zero] at h
    apply Subtype.ext
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (x : H)])
  obtain ⟨h, hh⟩ := LinearMap.surjective_of_injective hinj (⟨ψ, hψ⟩ : S)
  have he : τ (h : H) = ψ := congrArg Subtype.val hh
  have hn : ‖(h : H)‖ ≤ c * ‖ψ‖ := by
    by_cases hz : (h : H) = 0
    · simp only [hz, norm_zero]
      positivity
    have hp : 0 < ‖(h : H)‖ := norm_pos_iff.mpr hz
    have hl := hlo h h.property
    rw [he] at hl
    have hi : c * (inner ℂ (h : H) ψ).re ≤ c * (‖(h : H)‖ * ‖ψ‖) :=
      mul_le_mul_of_nonneg_left (re_inner_le_norm (𝕜 := ℂ) (h : H) ψ) hc.le
    apply (mul_le_mul_iff_right₀ hp).mp
    nlinarith
  refine ⟨h, h.property, he, hn, ?_⟩
  rw [he]
  calc
    _ ≤ ‖(h : H)‖ * ‖ψ‖ := re_inner_le_norm (𝕜 := ℂ) _ _
    _ ≤ (c * ‖ψ‖) * ‖ψ‖ := mul_le_mul_of_nonneg_right hn (norm_nonneg _)
    _ = _ := by ring
