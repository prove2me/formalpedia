-- Prove2me | solution 1 for NullConeGravity.finite_diamond_trace_bound
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-29T23:02:06.535131+00:00
-- url     : https://prove2.me/submissions/38157954-cd63-4794-9e56-f4498757157c

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.PiL2

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (A : H →L[ℂ] H) :
    ‖LinearMap.trace ℂ H A.toLinearMap‖ ≤ (Module.finrank ℂ H : ℝ) * ‖A‖ := by
  let b := stdOrthonormalBasis ℂ H
  have diagonal (i : Fin (Module.finrank ℂ H)) :
      ‖inner ℂ (b i) (A (b i))‖ ≤ ‖A‖ := by
    have unit : ‖b i‖ = 1 := b.orthonormal.1 i
    calc
      ‖inner ℂ (b i) (A (b i))‖ ≤ ‖b i‖ * ‖A (b i)‖ :=
        norm_inner_le_norm (𝕜 := ℂ) _ _
      _ = ‖A (b i)‖ := by rw [unit, one_mul]
      _ ≤ ‖A‖ := by simpa only [unit, mul_one] using A.le_opNorm (b i)
  rw [LinearMap.trace_eq_sum_inner A.toLinearMap b]
  calc
    ‖∑ i, inner ℂ (b i) (A (b i))‖ ≤ ∑ i, ‖inner ℂ (b i) (A (b i))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ : Fin (Module.finrank ℂ H), ‖A‖ := Finset.sum_le_sum fun i _ => diagonal i
    _ = (Module.finrank ℂ H : ℝ) * ‖A‖ := by simp [nsmul_eq_mul]
