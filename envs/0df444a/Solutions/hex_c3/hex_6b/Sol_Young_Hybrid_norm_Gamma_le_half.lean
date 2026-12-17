-- Prove2me | solution 1 for Young.Hybrid.norm_Gamma_le_half
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:06:06.092294+00:00
-- url     : https://prove2.me/submissions/82708811-e6ae-417e-8e41-bc651df00ec7

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Theorems.hex_07.hex_5a.Thm_Young_Hybrid_norm_Gamma_ratio_bounds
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

/-- `|Γ(x + ib)| ≤ C |Γ(1/2 + ib)| (1 + |b|)^{x - 1/2}` for `1/4 ≤ x ≤ B`. -/
theorem solution {B : ℝ} (hB : 1 / 2 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ x b : ℝ, 1 / 4 ≤ x → x ≤ B →
      ‖Complex.Gamma (x + b * I)‖ ≤
        C * ‖Complex.Gamma (((1 / 2 : ℝ) : ℂ) + b * I)‖ * (1 + |b|) ^ (x - 1 / 2) := by
  set δ : ℝ := 1 / 4 with hδ
  set K : ℝ := 1 / (2 * δ) + (1 / δ ^ 3 + 1 / δ ^ 2) / 3 + Real.log (B + 1) + Real.log (2 / δ)
    with hK
  have hK0 : 0 ≤ K := by
    have : 0 ≤ Real.log (B + 1) := Real.log_nonneg (by linarith)
    have : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by rw [hδ]; norm_num)
    rw [hK, hδ]; positivity
  refine ⟨Real.exp (K * B), Real.exp_pos _, fun x b hx hxB ↦ ?_⟩
  have hb1 : 0 < 1 + |b| := by positivity
  have hpow : ∀ u v : ℝ, (1 + |b|) ^ u * (1 + |b|) ^ v = (1 + |b|) ^ (u + v) := fun u v ↦
    (Real.rpow_add hb1 u v).symm
  have hG0 := norm_nonneg (Complex.Gamma (((1 / 2 : ℝ) : ℂ) + b * I))
  rcases le_total (1 / 2) x with h | h
  · have := (norm_Gamma_ratio_bounds (δ := δ) (A := B) (by norm_num) (by norm_num)
      (a' := 1 / 2) (a := x) (b := b) (by norm_num) h hxB).2
    refine this.trans ?_
    have hE : Real.exp (K * (x - 1 / 2)) ≤ Real.exp (K * B) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hK0)
    calc ‖Complex.Gamma (((1 / 2 : ℝ) : ℂ) + b * I)‖ *
          (Real.exp (K * (x - 1 / 2)) * (1 + |b|) ^ (x - 1 / 2))
        ≤ ‖Complex.Gamma (((1 / 2 : ℝ) : ℂ) + b * I)‖ *
          (Real.exp (K * B) * (1 + |b|) ^ (x - 1 / 2)) := by gcongr
      _ = _ := by ring
  · have hup := (norm_Gamma_ratio_bounds (δ := δ) (A := B) (by norm_num) (by norm_num)
      (a' := 1 / 4) (a := x) (b := b) (by norm_num) hx hxB).2
    have hlo := (norm_Gamma_ratio_bounds (δ := δ) (A := B) (by norm_num) (by norm_num)
      (a' := 1 / 4) (a := 1 / 2) (b := b) (by norm_num) (by norm_num) hB).1
    set g4 := ‖Complex.Gamma (((1 / 4 : ℝ) : ℂ) + b * I)‖
    set g2 := ‖Complex.Gamma (((1 / 2 : ℝ) : ℂ) + b * I)‖
    have hg4 : g4 ≤ g2 * (Real.exp (K * (1 / 4)) * (1 + |b|) ^ (-(1 / 4 : ℝ))) := by
      have e : (1 / 2 : ℝ) - 1 / 4 = 1 / 4 := by norm_num
      rw [e] at hlo
      have hp : 0 < Real.exp (-(K * (1 / 4))) * (1 + |b|) ^ (1 / 4 : ℝ) := by positivity
      rw [← le_div_iff₀ hp] at hlo
      refine hlo.trans (le_of_eq ?_)
      rw [div_eq_mul_inv, mul_inv, ← Real.exp_neg, neg_neg, ← Real.rpow_neg hb1.le]
    refine hup.trans ?_
    have hE : Real.exp (K * (1 / 4)) * Real.exp (K * (x - 1 / 4)) ≤ Real.exp (K * B) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith)
    calc g4 * (Real.exp (K * (x - 1 / 4)) * (1 + |b|) ^ (x - 1 / 4))
        ≤ g2 * (Real.exp (K * (1 / 4)) * (1 + |b|) ^ (-(1 / 4 : ℝ))) *
          (Real.exp (K * (x - 1 / 4)) * (1 + |b|) ^ (x - 1 / 4)) := by gcongr
      _ = g2 * (Real.exp (K * (1 / 4)) * Real.exp (K * (x - 1 / 4))) *
          ((1 + |b|) ^ (-(1 / 4 : ℝ)) * (1 + |b|) ^ (x - 1 / 4)) := by ring
      _ ≤ g2 * Real.exp (K * B) * ((1 + |b|) ^ (-(1 / 4 : ℝ)) * (1 + |b|) ^ (x - 1 / 4)) := by
          gcongr
      _ = Real.exp (K * B) * g2 * (1 + |b|) ^ (x - 1 / 2) := by
          rw [hpow]; ring_nf
