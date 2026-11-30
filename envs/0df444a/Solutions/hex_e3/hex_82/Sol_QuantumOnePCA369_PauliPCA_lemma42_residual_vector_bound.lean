-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.lemma42_residual_vector_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:33:10.630128+00:00
-- url     : https://prove2.me/submissions/656727a7-1f1a-4da2-8bcf-bac03bfeb72b

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
import Theorems.hex_bd.hex_5a.Thm_QuantumOnePCA369_PauliPCA_lemma42_eq3_inner_product_bound
import Theorems.hex_86.hex_56.Thm_QuantumOnePCA369_PauliPCA_lemma42_residual_noise_sq_bound
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace QuantumOnePCA369.PauliPCA.RVaux
open QuantumOnePCA369.PauliPCA
theorem vector_bound {d : ℕ} (lam : ℝ) (v : Fin d → ℂ) (ν ξ P : Matrix (Fin d) (Fin d) ℂ)
    (hlam : 0 ≤ lam) (hν : ν.PosSemidef) (hξ : ξ.IsHermitian)
    (hσ : (lam • vecMulVec v (star v) + ν + ξ).IsHermitian) (k : ℕ) (hk1 : 1 ≤ k) (hk : k < d)
    (hTop : IsTopKProj (lam • vecMulVec v (star v) + ν + ξ) P k) :
    (lam * (star v ⬝ᵥ v).re - ν.trace.re / k - ‖ξ‖) *
        Real.sqrt (star ((1 - P) *ᵥ v) ⬝ᵥ ((1 - P) *ᵥ v)).re ≤
      (Real.sqrt (ν.trace.re ^ 2 / k + 2 * ν.trace.re * ‖ξ‖) + ‖ξ‖) *
        Real.sqrt (star v ⬝ᵥ v).re := by
  have hip := lemma42_eq3_inner_product_bound lam v ν ξ P hν hξ hσ k hk1 hk hTop
  have hrn := lemma42_residual_noise_sq_bound lam v ν ξ P hlam hν hξ hσ k hk1 hk hTop
  set A := lam * (star v ⬝ᵥ v).re - ν.trace.re / k - ‖ξ‖
  set W := (star ((1 - P) *ᵥ v) ⬝ᵥ ((1 - P) *ᵥ v)).re
  set sw := Real.sqrt W
  set sv := Real.sqrt (star v ⬝ᵥ v).re
  set R := ν.trace.re ^ 2 / k + 2 * ν.trace.re * ‖ξ‖
  have hW : 0 ≤ W := by
    have := (Complex.nonneg_iff.1 ((PosSemidef.one (n := Fin d) (R := ℂ)).dotProduct_mulVec_nonneg
      ((1 - P) *ᵥ v))).1
    simpa using this
  have hsw : sw ^ 2 = W := Real.sq_sqrt hW
  have hsw0 : 0 ≤ sw := Real.sqrt_nonneg _
  have hsv0 : 0 ≤ sv := Real.sqrt_nonneg _
  have hn : ‖(1 - P) * ν‖ ≤ Real.sqrt R := Real.le_sqrt_of_sq_le hrn
  have hξ0 : 0 ≤ ‖ξ‖ := norm_nonneg _
  rcases eq_or_lt_of_le hsw0 with h0 | hpos
  · rw [← h0, mul_zero]; positivity
  · rw [← hsw] at hip
    have h1 : A * sw ≤ (‖(1 - P) * ν‖ + ‖ξ‖) * sv := by
      have : (A * sw) * sw ≤ ((‖(1 - P) * ν‖ + ‖ξ‖) * sv) * sw := by nlinarith
      exact le_of_mul_le_mul_right this hpos
    calc A * sw ≤ (‖(1 - P) * ν‖ + ‖ξ‖) * sv := h1
      _ ≤ (Real.sqrt R + ‖ξ‖) * sv := by gcongr
end QuantumOnePCA369.PauliPCA.RVaux
open Matrix QuantumOnePCA369.PauliPCA in
open scoped Matrix.Norms.L2Operator ComplexOrder in
theorem solution :
    ∀ {d : ℕ} (lam : ℝ) (v : Fin d → ℂ) (ν ξ P : Matrix (Fin d) (Fin d) ℂ), 0 ≤ lam → ν.PosSemidef → ξ.IsHermitian → (lam • vecMulVec v (star v) + ν + ξ).IsHermitian → ∀ (k : ℕ), 1 ≤ k → k < d → IsTopKProj (lam • vecMulVec v (star v) + ν + ξ) P k → (lam * (star v ⬝ᵥ v).re - ν.trace.re / k - ‖ξ‖) * Real.sqrt (star ((1 - P) *ᵥ v) ⬝ᵥ ((1 - P) *ᵥ v)).re ≤ (Real.sqrt (ν.trace.re ^ 2 / k + 2 * ν.trace.re * ‖ξ‖) + ‖ξ‖) * Real.sqrt (star v ⬝ᵥ v).re := by
  intro d lam v ν ξ P hlam hν hξ hσ k hk1 hk hTop
  exact QuantumOnePCA369.PauliPCA.RVaux.vector_bound lam v ν ξ P hlam hν hξ hσ k hk1 hk hTop
