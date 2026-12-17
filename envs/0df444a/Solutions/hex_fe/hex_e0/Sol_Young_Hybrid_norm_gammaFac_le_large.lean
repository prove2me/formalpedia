-- Prove2me | solution 1 for Young.Hybrid.norm_gammaFac_le_large
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:15:08.369853+00:00
-- url     : https://prove2.me/submissions/e2c49086-5356-4d96-9459-9f283ea8c2ca

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Theorems.hex_4a.hex_06.Thm_Young_Hybrid_Gamma_quot_le_large
import Theorems.hex_b6.hex_cf.Thm_Young_Hybrid_norm_gammaFac
import Mathlib

/-!
# The gamma factor `γ_s(r)` for `Re s ≥ 1/2` (Theorem 1.5, stage E)

`norm_gammaFac_le_large`: for `1/2 ≤ σ ≤ A`,
`|γ_{σ+iy}(r)| ≤ C ((1 + |y|)(1 + |r|))^{2σ - 1}`.

The numerator `Γ(σ/2 + ib)` is compared with `Γ(1/2 + ib)` by `norm_Gamma_ratio_bounds`. The
denominator `Γ((1-σ)/2 + ib)` may have negative real part, so it is inverted by the reflection
formula, `1/|Γ(z)| = |Γ(1-z)| |sin πz| / π ≤ |Γ(1-z)| cosh(πb) / π`, and `|Γ(1/2 + ib)|² =
π / cosh(πb)` cancels the hyperbolic cosine.
-/

open Complex

namespace Young.Hybrid











end Young.Hybrid



open Complex
open Young
open Young.Hybrid

/-- **The gamma factor for `1/2 ≤ Re s ≤ A`.** -/
theorem solution {A : ℝ} (hA : 1 / 2 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ y r : ℝ, 1 / 2 ≤ σ → σ ≤ A →
      ‖gammaFac (σ + y * I) r‖ ≤ C * ((1 + |y|) * (1 + |r|)) ^ (2 * σ - 1) := by
  obtain ⟨C, hC, hCq⟩ := Gamma_quot_le_large hA
  refine ⟨C ^ 2, by positivity, fun σ y r h1 h2 ↦ ?_⟩
  rw [norm_gammaFac]
  set P : ℝ := (1 + |y|) * (1 + |r|)
  have hP : 1 ≤ P := by
    have := abs_nonneg y; have := abs_nonneg r; simp only [P]; nlinarith
  have hb : ∀ b : ℝ, |b| ≤ |y| + |r| → 1 + |b / 2| ≤ P := by
    intro b hb
    rw [abs_div, abs_two]
    have := abs_nonneg y; have := abs_nonneg r; simp only [P]; nlinarith
  have hyr1 : |y + r| ≤ |y| + |r| := abs_add_le y r
  have hyr2 : |y - r| ≤ |y| + |r| := abs_sub _ _
  have hq : ∀ b : ℝ, |b| ≤ |y| + |r| →
      ‖Complex.Gamma ((σ / 2 : ℝ) + ((b / 2 : ℝ) : ℂ) * I)‖ /
        ‖Complex.Gamma (((1 - σ) / 2 : ℝ) + ((b / 2 : ℝ) : ℂ) * I)‖ ≤ C * P ^ (σ - 1 / 2) := by
    intro b hb'
    refine (hCq σ (b / 2) h1 h2).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (hb b hb') (by linarith)) hC
  have hπ : Real.pi ^ (1 - 2 * σ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by linarith)
  have hq1 := hq (y + r) hyr1
  have hq2 := hq (y - r) hyr2
  have hP0 : 0 ≤ C * P ^ (σ - 1 / 2) := by positivity
  calc Real.pi ^ (1 - 2 * σ) * _ * _ ≤ 1 * (C * P ^ (σ - 1 / 2)) * (C * P ^ (σ - 1 / 2)) := by
        gcongr
    _ = C ^ 2 * (P ^ (σ - 1 / 2) * P ^ (σ - 1 / 2)) := by ring
    _ = C ^ 2 * P ^ (2 * σ - 1) := by
        rw [← Real.rpow_add (by linarith)]; ring_nf
