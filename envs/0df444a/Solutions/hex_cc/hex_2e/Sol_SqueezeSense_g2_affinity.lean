-- Prove2me | solution 1 for SqueezeSense.g2_affinity
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-11T22:56:53.478659+00:00
-- url     : https://prove2.me/submissions/4be00da9-7489-4922-a878-93918fbabeae

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_9e.hex_c9.Def_SqueezeSense_Simplified

/-!
# The Gaussian affinity identity

The quantitative lemmas `lemma_37`, `lemma_47` of the SqueezeSense mission (and the local-law
analysis behind `lemma_38`, `lemma_48`) rest on one computation: the Bhattacharyya affinity of two
isotropic Gaussian densities with the same variance is `exp(-‖μ₁-μ₂‖²/(8v))`.

Nothing here mentions a protocol: it is the Gaussian substrate, stated for every pair of means in
`E2` and every `v > 0`.

* `g2_pos`, `sqrt_g2_mul` : the pointwise square root of a product of two densities;
* `norm_split` : completing the square (parallelogram identity);
* `g2_affinity` : `∫ y, √(g2 μ₁ v y * g2 μ₂ v y) = exp(-‖μ₁-μ₂‖²/(8v))`.
-/

open MeasureTheory

namespace SqueezeSense

lemma g2_pos {v : ℝ} (hv : 0 < v) (μ y : E2) : 0 < g2 μ v y := by
  unfold g2
  exact mul_pos (by positivity) (Real.exp_pos _)

lemma g2_nonneg {v : ℝ} (hv : 0 < v) (μ y : E2) : 0 ≤ g2 μ v y := (g2_pos hv μ y).le

/-- The square root of a product of two isotropic Gaussian densities with the same `v`. -/
lemma sqrt_g2_mul {v : ℝ} (hv : 0 < v) (μ₁ μ₂ y : E2) :
    Real.sqrt (g2 μ₁ v y * g2 μ₂ v y) =
      (2 * Real.pi * v)⁻¹ *
        Real.exp (-(‖y - μ₁‖ ^ 2 + ‖y - μ₂‖ ^ 2) / (4 * v)) := by
  have hc : (0 : ℝ) < 2 * Real.pi * v := by positivity
  set B : ℝ := (‖y - μ₁‖ ^ 2 + ‖y - μ₂‖ ^ 2) / (4 * v) with hB
  have key : g2 μ₁ v y * g2 μ₂ v y =
      ((2 * Real.pi * v)⁻¹ * Real.exp (-B)) * ((2 * Real.pi * v)⁻¹ * Real.exp (-B)) := by
    have hcomb : -(‖y - μ₁‖ ^ 2) / (2 * v) + -(‖y - μ₂‖ ^ 2) / (2 * v) = -B + -B := by
      rw [hB]; field_simp; ring
    unfold g2
    calc (2 * Real.pi * v)⁻¹ * Real.exp (-(‖y - μ₁‖ ^ 2) / (2 * v)) *
          ((2 * Real.pi * v)⁻¹ * Real.exp (-(‖y - μ₂‖ ^ 2) / (2 * v)))
        = ((2 * Real.pi * v)⁻¹ * (2 * Real.pi * v)⁻¹) *
            (Real.exp (-(‖y - μ₁‖ ^ 2) / (2 * v)) *
              Real.exp (-(‖y - μ₂‖ ^ 2) / (2 * v))) := by ring
      _ = ((2 * Real.pi * v)⁻¹ * (2 * Real.pi * v)⁻¹) *
            (Real.exp (-B) * Real.exp (-B)) := by rw [← Real.exp_add, hcomb, Real.exp_add]
      _ = ((2 * Real.pi * v)⁻¹ * Real.exp (-B)) * ((2 * Real.pi * v)⁻¹ * Real.exp (-B)) := by
            ring
  rw [key, Real.sqrt_mul_self (by positivity), hB, neg_div]

/-- Completing the square: `‖y-μ₁‖² + ‖y-μ₂‖² = 2‖y - (μ₁+μ₂)/2‖² + ‖μ₁-μ₂‖²/2`. -/
lemma norm_split (μ₁ μ₂ y : E2) :
    ‖y - μ₁‖ ^ 2 + ‖y - μ₂‖ ^ 2 =
      2 * ‖y - (2:ℝ)⁻¹ • (μ₁ + μ₂)‖ ^ 2 + ‖μ₁ - μ₂‖ ^ 2 / 2 := by
  have hp := parallelogram_law_with_norm (𝕜 := ℝ)
    (y - (2:ℝ)⁻¹ • (μ₁ + μ₂)) ((2:ℝ)⁻¹ • (μ₂ - μ₁))
  have e1 : y - (2:ℝ)⁻¹ • (μ₁ + μ₂) + (2:ℝ)⁻¹ • (μ₂ - μ₁) = y - μ₁ := by module
  have e2 : y - (2:ℝ)⁻¹ • (μ₁ + μ₂) - (2:ℝ)⁻¹ • (μ₂ - μ₁) = y - μ₂ := by module
  rw [e1, e2] at hp
  have e3 : ‖(2:ℝ)⁻¹ • (μ₂ - μ₁)‖ ^ 2 = ‖μ₁ - μ₂‖ ^ 2 / 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹),
      norm_sub_rev μ₂ μ₁]
    ring
  rw [e3] at hp
  linarith [hp]

/-- The affinity of two isotropic Gaussian densities: `exp(-‖μ₁-μ₂‖²/(8v))`. -/
theorem g2_affinity {v : ℝ} (hv : 0 < v) (μ₁ μ₂ : E2) :
    ∫ y : E2, Real.sqrt (g2 μ₁ v y * g2 μ₂ v y) =
      Real.exp (-(‖μ₁ - μ₂‖ ^ 2) / (8 * v)) := by
  have hc : (0 : ℝ) < 2 * Real.pi * v := by positivity
  have hfr : Module.finrank ℝ E2 = 2 := by simp [E2]
  set m : E2 := (2:ℝ)⁻¹ • (μ₁ + μ₂) with hm
  have hstep : ∀ y : E2, Real.sqrt (g2 μ₁ v y * g2 μ₂ v y) =
      (2 * Real.pi * v)⁻¹ * Real.exp (-(‖μ₁ - μ₂‖ ^ 2) / (8 * v)) *
        Real.exp (-(1 / (2 * v)) * ‖y - m‖ ^ 2) := by
    intro y
    rw [sqrt_g2_mul hv, norm_split μ₁ μ₂ y]
    have hexp : -(2 * ‖y - (2:ℝ)⁻¹ • (μ₁ + μ₂)‖ ^ 2 + ‖μ₁ - μ₂‖ ^ 2 / 2) / (4 * v) =
        -(‖μ₁ - μ₂‖ ^ 2) / (8 * v) + -(1 / (2 * v)) * ‖y - (2:ℝ)⁻¹ • (μ₁ + μ₂)‖ ^ 2 := by
      field_simp; ring
    rw [hexp, Real.exp_add, ← hm]
    ring
  have hshift : ∫ y : E2, Real.exp (-(1 / (2 * v)) * ‖y - m‖ ^ 2) =
      ∫ u : E2, Real.exp (-(1 / (2 * v)) * ‖u‖ ^ 2) :=
    integral_sub_right_eq_self (fun u : E2 => Real.exp (-(1 / (2 * v)) * ‖u‖ ^ 2)) m
  have hb : (0 : ℝ) < 1 / (2 * v) := by positivity
  have hgauss : ∫ u : E2, Real.exp (-(1 / (2 * v)) * ‖u‖ ^ 2) = 2 * Real.pi * v := by
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb, hfr]
    norm_num
    field_simp
  calc ∫ y : E2, Real.sqrt (g2 μ₁ v y * g2 μ₂ v y)
      = ∫ y : E2, (2 * Real.pi * v)⁻¹ * Real.exp (-(‖μ₁ - μ₂‖ ^ 2) / (8 * v)) *
          Real.exp (-(1 / (2 * v)) * ‖y - m‖ ^ 2) :=
        integral_congr_ae (Filter.Eventually.of_forall hstep)
    _ = (2 * Real.pi * v)⁻¹ * Real.exp (-(‖μ₁ - μ₂‖ ^ 2) / (8 * v)) *
          ∫ y : E2, Real.exp (-(1 / (2 * v)) * ‖y - m‖ ^ 2) := by
        rw [integral_const_mul]
    _ = (2 * Real.pi * v)⁻¹ * Real.exp (-(‖μ₁ - μ₂‖ ^ 2) / (8 * v)) *
          (2 * Real.pi * v) := by rw [hshift, hgauss]
    _ = Real.exp (-(‖μ₁ - μ₂‖ ^ 2) / (8 * v)) := by
        field_simp

/-- The squared distance of two explicit phase-space points. -/
lemma norm_vec2_sub_sq (x p x' p' : ℝ) :
    ‖vec2 x p - vec2 x' p'‖ ^ 2 = (x - x') ^ 2 + (p - p') ^ 2 := by
  simp [vec2, E2, Fin.sum_univ_two, PiLp.norm_sq_eq_of_L2]

/-- **The local affinity of a Condition-2 node** of the CV Learning Parity analysis
(`pParity`, `Def_SqueezeSense_Simplified`): the affinity of the outcome laws of the node with
coefficients `(a, b)` under the sign patterns `ξ`, `ξ'` is `exp(-‖Δμ‖²/(8v))`, `Δμ` the difference
of the two mean vectors.  This is the input to the paper's (H76)/(H77) local-factor bound. -/
theorem pParity_affinity {v : ℝ} (hv : 0 < v) {t : ℕ} (a b : Fin t → ℝ)
    (ξ ξ' : Fin t → Bool) :
    ∫ y : E2, Real.sqrt (pParity v a b ξ y * pParity v a b ξ' y) =
      Real.exp (-(‖vec2 (∑ j, a j * bit (ξ j)) (∑ j, b j * bit (ξ j)) -
          vec2 (∑ j, a j * bit (ξ' j)) (∑ j, b j * bit (ξ' j))‖ ^ 2) / (8 * v)) :=
  g2_affinity hv _ _

/-- The same local affinity, in the form in which the paper's local-factor bound (H76) uses it: the
exponent is the squared length of the coefficient vector `Σ_j (bit ξ_j - bit ξ'_j)(a_j, b_j)`. -/
theorem pParity_affinity_coeff {v : ℝ} (hv : 0 < v) {t : ℕ} (a b : Fin t → ℝ)
    (ξ ξ' : Fin t → Bool) :
    ∫ y : E2, Real.sqrt (pParity v a b ξ y * pParity v a b ξ' y) =
      Real.exp (-(((∑ j, a j * bit (ξ j)) - (∑ j, a j * bit (ξ' j))) ^ 2 +
          ((∑ j, b j * bit (ξ j)) - (∑ j, b j * bit (ξ' j))) ^ 2) / (8 * v)) := by
  rw [pParity_affinity hv, norm_vec2_sub_sq]

/-- The `L²` inner product of two isotropic Gaussian densities with the same variance:
`∫ y, g2 μ₁ v y * g2 μ₂ v y = (4πv)⁻¹ exp(-‖μ₁-μ₂‖²/(4v))`.  Companion of `g2_affinity` for
`χ²`-type (second-moment) bounds on the local outcome laws. -/
theorem g2_mul_integral {v : ℝ} (hv : 0 < v) (μ₁ μ₂ : E2) :
    ∫ y : E2, g2 μ₁ v y * g2 μ₂ v y =
      (4 * Real.pi * v)⁻¹ * Real.exp (-(‖μ₁ - μ₂‖ ^ 2) / (4 * v)) := by
  have hc : (0 : ℝ) < 2 * Real.pi * v := by positivity
  have hfr : Module.finrank ℝ E2 = 2 := by simp [E2]
  have hstep : ∀ y : E2, g2 μ₁ v y * g2 μ₂ v y =
      ((2 * Real.pi * v)⁻¹ * (2 * Real.pi * v)⁻¹) *
          Real.exp (-(‖μ₁ - μ₂‖ ^ 2) / (4 * v)) *
        Real.exp (-(1 / v) * ‖y - (2:ℝ)⁻¹ • (μ₁ + μ₂)‖ ^ 2) := by
    intro y
    have hsum : -(‖y - μ₁‖ ^ 2) / (2 * v) + -(‖y - μ₂‖ ^ 2) / (2 * v) =
        -(‖μ₁ - μ₂‖ ^ 2) / (4 * v) + -(1 / v) * ‖y - (2:ℝ)⁻¹ • (μ₁ + μ₂)‖ ^ 2 := by
      have hs := norm_split μ₁ μ₂ y
      field_simp
      linarith [hs]
    unfold g2
    calc (2 * Real.pi * v)⁻¹ * Real.exp (-(‖y - μ₁‖ ^ 2) / (2 * v)) *
          ((2 * Real.pi * v)⁻¹ * Real.exp (-(‖y - μ₂‖ ^ 2) / (2 * v)))
        = ((2 * Real.pi * v)⁻¹ * (2 * Real.pi * v)⁻¹) *
            (Real.exp (-(‖y - μ₁‖ ^ 2) / (2 * v)) *
              Real.exp (-(‖y - μ₂‖ ^ 2) / (2 * v))) := by ring
      _ = ((2 * Real.pi * v)⁻¹ * (2 * Real.pi * v)⁻¹) *
            (Real.exp (-(‖μ₁ - μ₂‖ ^ 2) / (4 * v)) *
              Real.exp (-(1 / v) * ‖y - (2:ℝ)⁻¹ • (μ₁ + μ₂)‖ ^ 2)) := by
            rw [← Real.exp_add, hsum, Real.exp_add]
      _ = ((2 * Real.pi * v)⁻¹ * (2 * Real.pi * v)⁻¹) *
            Real.exp (-(‖μ₁ - μ₂‖ ^ 2) / (4 * v)) *
          Real.exp (-(1 / v) * ‖y - (2:ℝ)⁻¹ • (μ₁ + μ₂)‖ ^ 2) := by ring
  have hshift : ∫ y : E2, Real.exp (-(1 / v) * ‖y - (2:ℝ)⁻¹ • (μ₁ + μ₂)‖ ^ 2) =
      ∫ u : E2, Real.exp (-(1 / v) * ‖u‖ ^ 2) :=
    integral_sub_right_eq_self
      (fun u : E2 => Real.exp (-(1 / v) * ‖u‖ ^ 2)) ((2:ℝ)⁻¹ • (μ₁ + μ₂))
  have hb : (0 : ℝ) < 1 / v := by positivity
  have hgauss : ∫ u : E2, Real.exp (-(1 / v) * ‖u‖ ^ 2) = Real.pi * v := by
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb, hfr]
    norm_num
  calc ∫ y : E2, g2 μ₁ v y * g2 μ₂ v y
      = ∫ y : E2, ((2 * Real.pi * v)⁻¹ * (2 * Real.pi * v)⁻¹) *
          Real.exp (-(‖μ₁ - μ₂‖ ^ 2) / (4 * v)) *
            Real.exp (-(1 / v) * ‖y - (2:ℝ)⁻¹ • (μ₁ + μ₂)‖ ^ 2) :=
        integral_congr_ae (Filter.Eventually.of_forall hstep)
    _ = ((2 * Real.pi * v)⁻¹ * (2 * Real.pi * v)⁻¹) *
          Real.exp (-(‖μ₁ - μ₂‖ ^ 2) / (4 * v)) *
            ∫ y : E2, Real.exp (-(1 / v) * ‖y - (2:ℝ)⁻¹ • (μ₁ + μ₂)‖ ^ 2) := by
        rw [integral_const_mul]
    _ = (4 * Real.pi * v)⁻¹ * Real.exp (-(‖μ₁ - μ₂‖ ^ 2) / (4 * v)) := by
        rw [hshift, hgauss]
        field_simp
        norm_num

end SqueezeSense

open SqueezeSense in
/-- The affinity of two isotropic Gaussian densities with equal variance. -/
theorem solution {v : ℝ} (hv : 0 < v) (μ₁ μ₂ : E2) :
    ∫ y : E2, Real.sqrt (g2 μ₁ v y * g2 μ₂ v y) =
      Real.exp (-(‖μ₁ - μ₂‖ ^ 2) / (8 * v)) :=
  SqueezeSense.g2_affinity hv μ₁ μ₂
