-- Prove2me | solution 1 for Young.Hybrid.kernel_identity
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:41:24.632696+00:00
-- url     : https://prove2.me/submissions/ad534553-de2e-480b-8dfa-cb9a745f37e8

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Theorems.hex_af.hex_f3.Thm_Young_Hybrid_integral_gaussSum_prime
import Theorems.hex_6d.hex_ed.Thm_Young_Hybrid_integral_kernel_expSum
import Mathlib

/-!
# A Gaussian form of Gallagher's lemma

For a finite sum `S(t) = ∑_n d_n e^{i t λ_n}` and `T > 0`,

`∫ e^{−π t²/T²} |S(t)|² dt = (T²/π) ∫ |∑_n d_n e^{−a (x − λ_n)²}|² dx`,  `a = T²/(2π)`

(`kernel_identity`). Both sides equal `T ∑_{m,n} d_m \bar d_n e^{−T²(λ_m − λ_n)²/(4π)}`. This turns
the mean square of `S` over `|t| ≤ T` into a mean square, over `x`, of sums whose coefficients
are concentrated on `|λ_n − x| ≲ 1/T`. It replaces Gallagher's lemma (which needs Plancherel
for step functions) in the proof of the hybrid large sieve.
-/

open Complex MeasureTheory Finset

namespace Young.Hybrid





/-! ### The identity -/

section identity

variable (s : Finset ℕ) (d : ℕ → ℂ) (lam : ℕ → ℝ)

















end identity

end Young.Hybrid



open Complex MeasureTheory Finset
open Young
open Young.Hybrid
variable (s : Finset ℕ) (d : ℕ → ℂ) (lam : ℕ → ℝ)

/-- **The Gaussian form of Gallagher's lemma.** With `a = T²/(2π)`,
`∫ e^{−π t²/T²} |S(t)|² dt = (T²/π) ∫ |∑_n d_n e^{−a (x − λ_n)²}|² dx`. -/
theorem solution {T : ℝ} (hT : 0 < T) :
    ∫ t : ℝ, Real.exp (-(Real.pi / T ^ 2) * t ^ 2) * ‖expSum s d lam t‖ ^ 2 =
      T ^ 2 / Real.pi * ∫ x : ℝ, ‖gaussSum' s d lam (T ^ 2 / (2 * Real.pi)) x‖ ^ 2 := by
  have ha : 0 < T ^ 2 / (2 * Real.pi) := by positivity
  apply ofReal_injective
  rw [integral_kernel_expSum s d lam hT, ofReal_mul, integral_gaussSum_prime s d lam ha, mul_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  have hs : Real.sqrt (Real.pi / (2 * (T ^ 2 / (2 * Real.pi)))) = Real.pi / T := by
    rw [show Real.pi / (2 * (T ^ 2 / (2 * Real.pi))) = (Real.pi / T) ^ 2 by
      field_simp]
    exact Real.sqrt_sq (by positivity)
  rw [hs]
  have he : T ^ 2 / (2 * Real.pi) * (lam m - lam n) ^ 2 / 2 =
      T ^ 2 * (lam m - lam n) ^ 2 / (4 * Real.pi) := by field_simp; ring
  rw [he]
  have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hT' : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT.ne'
  push_cast
  field_simp
