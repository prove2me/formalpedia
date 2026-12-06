-- Prove2me | solution 1 for FiniteEnergyPlane.norm_le_of_symm_of_norm_dbar_le
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-05T23:32:20.810101+00:00
-- url     : https://prove2.me/submissions/de7a969b-2ef1-44f3-b366-b518287e6bd2

import Mathlib



namespace FiniteEnergyPlane

open scoped ComplexConjugate

/-- A symmetric real-bilinear map `B : ℂ × ℂ → ℂ` is bounded by its partial map at any nonzero
vector `ζ`, divided by `‖ζ‖`, plus a bound for `v ↦ B v 1 + i B v i`. -/
theorem norm_le_of_symm_of_norm_dbar_le_aux (B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ)
    (hB : ∀ v u, B v u = B u v) (ζ : ℂ) (hζ : ζ ≠ 0) (M : ℝ)
    (hM : ∀ v, ‖B v 1 + Complex.I * B v Complex.I‖ ≤ M * ‖v‖) :
    ‖B‖ ≤ 2 * (‖B ζ‖ / ‖ζ‖ + M) := by
  have es_alg_I_mul : ∀ (L : ℂ →L[ℝ] ℂ) (ζ : ℂ),
      L (Complex.I * ζ) = Complex.I * L ζ -
        Complex.I * conj ζ * (L 1 + Complex.I * L Complex.I) := by
    intro L ζ
    have hz : ζ = (ζ.re : ℝ) • (1 : ℂ) + (ζ.im : ℝ) • Complex.I := by
      apply Complex.ext <;> simp
    have hIz : Complex.I * ζ = (ζ.re : ℝ) • Complex.I + (-ζ.im : ℝ) • (1 : ℂ) := by
      apply Complex.ext <;> simp
    have hcz : conj ζ = (ζ.re : ℂ) - (ζ.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    have hLz : L ζ = (ζ.re : ℂ) * L 1 + (ζ.im : ℂ) * L Complex.I := by
      conv_lhs => rw [hz]
      rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
    rw [hIz, map_add, map_smul, map_smul, hcz, hLz]
    simp only [Complex.real_smul, Complex.ofReal_neg]
    linear_combination ((ζ.re : ℂ) * L Complex.I - (ζ.im : ℂ) * L 1 -
      (ζ.im : ℂ) * Complex.I * L Complex.I) * Complex.I_sq
  have es_alg_norm_apply_le : ∀ (L : ℂ →L[ℝ] ℂ) (ζ : ℂ) (hζ : ζ ≠ 0) (u : ℂ),
      ‖L u‖ ≤ 2 * ‖u‖ * (‖L ζ‖ / ‖ζ‖ + ‖L 1 + Complex.I * L Complex.I‖) := by
    intro L ζ hζ u
    set N := L 1 + Complex.I * L Complex.I
    set r : ℂ := u / ζ
    have hζn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
    have hu : u = (r.re : ℝ) • ζ + (r.im : ℝ) • (Complex.I * ζ) := by
      have : u = r * ζ := by simp [r, div_mul_cancel₀ u hζ]
      rw [this]
      conv_lhs => rw [← Complex.re_add_im r]
      simp only [Complex.real_smul]; ring
    have hIζ : ‖L (Complex.I * ζ)‖ ≤ ‖L ζ‖ + ‖ζ‖ * ‖N‖ := by
      rw [es_alg_I_mul]
      refine (norm_sub_le _ _).trans ?_
      simp [N, norm_mul, Complex.norm_conj]
    have hr : ‖r‖ = ‖u‖ / ‖ζ‖ := by simp [r, norm_div]
    have hre : |r.re| ≤ ‖r‖ := Complex.abs_re_le_norm r
    have him : |r.im| ≤ ‖r‖ := Complex.abs_im_le_norm r
    calc ‖L u‖ = ‖(r.re : ℝ) • L ζ + (r.im : ℝ) • L (Complex.I * ζ)‖ := by
          rw [hu, map_add, map_smul, map_smul]
      _ ≤ |r.re| * ‖L ζ‖ + |r.im| * ‖L (Complex.I * ζ)‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ ‖r‖ * ‖L ζ‖ + ‖r‖ * (‖L ζ‖ + ‖ζ‖ * ‖N‖) := by gcongr
      _ = ‖u‖ * (2 * (‖L ζ‖ / ‖ζ‖) + ‖N‖) := by
          rw [hr]; field_simp; ring
      _ ≤ 2 * ‖u‖ * (‖L ζ‖ / ‖ζ‖ + ‖N‖) := by
          have : 0 ≤ ‖u‖ := norm_nonneg _
          have : 0 ≤ ‖N‖ := norm_nonneg _
          nlinarith
  have hζn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
  have hM0 : 0 ≤ M := by
    have h := hM 1
    simp only [norm_one, mul_one] at h
    exact (norm_nonneg _).trans h
  have hK : 0 ≤ 2 * (‖B ζ‖ / ‖ζ‖ + M) := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun v => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  have h1 := es_alg_norm_apply_le (B v) ζ hζ u
  have h2 : ‖B v ζ‖ ≤ ‖B ζ‖ * ‖v‖ := by rw [hB]; exact (B ζ).le_opNorm v
  have h3 := hM v
  calc ‖B v u‖ ≤ 2 * ‖u‖ * (‖B v ζ‖ / ‖ζ‖ + ‖B v 1 + Complex.I * B v Complex.I‖) := h1
    _ ≤ 2 * ‖u‖ * (‖B ζ‖ * ‖v‖ / ‖ζ‖ + M * ‖v‖) := by gcongr
    _ = 2 * (‖B ζ‖ / ‖ζ‖ + M) * ‖v‖ * ‖u‖ := by ring

end FiniteEnergyPlane

open FiniteEnergyPlane

theorem solution (B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ)
    (hB : ∀ v u, B v u = B u v) (ζ : ℂ) (hζ : ζ ≠ 0) (M : ℝ)
    (hM : ∀ v, ‖B v 1 + Complex.I * B v Complex.I‖ ≤ M * ‖v‖) :
    ‖B‖ ≤ 2 * (‖B ζ‖ / ‖ζ‖ + M) :=
  norm_le_of_symm_of_norm_dbar_le_aux B hB ζ hζ M hM
