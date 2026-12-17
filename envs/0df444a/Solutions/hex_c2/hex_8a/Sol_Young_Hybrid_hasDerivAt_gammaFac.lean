-- Prove2me | solution 1 for Young.Hybrid.hasDerivAt_gammaFac
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:57:41.938816+00:00
-- url     : https://prove2.me/submissions/f932ba80-2715-4b51-82bf-5dfeefb63cab

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Theorems.hex_37.hex_17.Thm_Young_Hybrid_hasDerivAt_GammaR_lin
import Mathlib

/-!
# Derivatives of the gamma factor `γ_s(r)` (Theorem 1.5, stage A1)

For `0 < σ₀ ≤ σ ≤ 1/2` and all real `y`, `r` (with `s = σ + iy`):
`|∂_r^j γ_s(r)| ≤ C (1 + |y|)^5 (1 + |r|)^{2σ - 1 - j}` for `j ≤ 2`.

The proof writes `γ' = γ L` with `L = (i/2)(ψ(a₊) - ψ(b₊) - ψ(a₋) + ψ(b₋))`, where
`a₊ = (s + ir)/2`, `b₊ = (1 - s + ir)/2`, `a₋ = (s - ir)/2`, `b₋ = (1 - s - ir)/2`.
Each pair `a, b` differs by `s - 1/2`, and the segment between them stays at distance
`≥ (σ₀/4)(1 + |r|)/(1 + |y|)` from `0`; so the mean value theorem with `|ψ'(z)| ≪ 1/|z|`
bounds `L`, and `ψ'(z) = 1/z + O(|z|^{-2})` bounds `L'`.
-/

open Filter Topology Set Metric

namespace Young.Hybrid















/-! ### Distance from `0` along the segments -/











/-! ### Derivatives -/





theorem gammaFac_eq_C (s : ℂ) (r : ℝ) : gammaFac s r = gammaFacC s r := rfl









/-- The four real parts are positive for real `w` when `0 < Re s < 1`. -/
theorem gf_re_pos {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) (r : ℝ) :
    0 < (s + (r : ℂ) * Complex.I).re ∧ 0 < (s + (r : ℂ) * -Complex.I).re ∧
    0 < (1 - s + (r : ℂ) * Complex.I).re ∧ 0 < (1 - s + (r : ℂ) * -Complex.I).re := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith







/-! ### Bounds for `L` and `L'` -/









/-! ### The derivative bounds -/





end Young.Hybrid



open Filter Topology Set Metric
open Young
open Young.Hybrid

theorem solution {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) (r : ℝ) :
    HasDerivAt (fun r : ℝ ↦ gammaFac s r) (gammaFac s r * gfL s r) r := by
  obtain ⟨p1, p2, p3, p4⟩ := gf_re_pos h0 h1 r
  have d1 := hasDerivAt_GammaR_lin (c := s) (k := Complex.I) (w := r) p1
  have d2 := hasDerivAt_GammaR_lin (c := s) (k := -Complex.I) (w := r) p2
  have d3 := hasDerivAt_GammaR_lin (c := 1 - s) (k := Complex.I) (w := r) p3
  have d4 := hasDerivAt_GammaR_lin (c := 1 - s) (k := -Complex.I) (w := r) p4
  have n3 := Complex.Gammaℝ_ne_zero_of_re_pos p3
  have n4 := Complex.Gammaℝ_ne_zero_of_re_pos p4
  have h := (d1.mul d2).div (d3.mul d4) (mul_ne_zero n3 n4)
  have e : gammaFacC s = fun w ↦ Complex.Gammaℝ (s + w * Complex.I) *
      Complex.Gammaℝ (s + w * -Complex.I) / (Complex.Gammaℝ (1 - s + w * Complex.I) *
        Complex.Gammaℝ (1 - s + w * -Complex.I)) := by
    ext w; simp only [gammaFacC, mul_neg, ← sub_eq_add_neg]
  have h' : HasDerivAt (gammaFacC s) (gammaFac s r * gfL s r) r := by
    rw [e]
    convert h using 1
    all_goals try (with_reducible_and_instances rfl)
    simp only [Pi.mul_apply, Pi.div_apply, gammaFac_eq_C, gammaFacC, gfL, mul_neg,
      ← sub_eq_add_neg] at n4 ⊢
    field_simp
    ring
  exact h'.comp_ofReal
