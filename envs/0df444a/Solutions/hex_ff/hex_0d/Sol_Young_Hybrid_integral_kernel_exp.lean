-- Prove2me | solution 1 for Young.Hybrid.integral_kernel_exp
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:38:38.516324+00:00
-- url     : https://prove2.me/submissions/a267bfc3-cb1a-4179-98eb-23d527f5baa0

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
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

/-- `∫ e^{−π t²/T²} e^{i u t} dt = T e^{−T² u²/(4π)}`. -/
theorem solution {T : ℝ} (hT : 0 < T) (u : ℝ) :
    ∫ t : ℝ, cexp (-((Real.pi / T ^ 2 : ℝ) : ℂ) * t ^ 2 + (u * I) * t + 0) =
      T * cexp (-((T ^ 2 * u ^ 2 / (4 * Real.pi) : ℝ) : ℂ)) := by
  have hb : (-((Real.pi / T ^ 2 : ℝ) : ℂ)).re < 0 := by
    simp only [neg_re, ofReal_re, Left.neg_neg_iff]; positivity
  rw [integral_cexp_quadratic hb (u * I) 0]
  have h1 : ((Real.pi : ℂ) / -(-((Real.pi / T ^ 2 : ℝ) : ℂ))) = ((T ^ 2 : ℝ) : ℂ) := by
    have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have hT' : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT.ne'
    push_cast; field_simp
  have h2 : ((T ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = T := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow (by positivity)]
    congr 1
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hT.le]
  rw [h1, h2]
  congr 2
  have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hT' : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT.ne'
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring
