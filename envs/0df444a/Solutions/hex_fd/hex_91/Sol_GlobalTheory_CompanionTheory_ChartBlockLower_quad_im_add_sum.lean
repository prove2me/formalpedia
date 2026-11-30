-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ChartBlockLower.quad_im_add_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:38:40.723436+00:00
-- url     : https://prove2.me/submissions/2d44dc15-2e3a-46b2-9abb-dbeed9600e76

import Mathlib
import Definitions.hex_49.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ImLowerOnKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Matrix Filter Topology
open scoped BigOperators ComplexOrder
namespace GlobalTheory.CompanionTheory.ChartBlockLower
private theorem dotProduct_sum' {g a : ℕ} (v : Fin g → ℝ) (w : Fin a → Fin g → ℝ) :
    v ⬝ᵥ (∑ j, w j) = ∑ j, v ⬝ᵥ w j := by
  simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm
end GlobalTheory.CompanionTheory.ChartBlockLower
end

set_option autoImplicit false
open Matrix Filter Topology
open scoped BigOperators ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartBlockLower
namespace GlobalTheory.CompanionTheory.ChartBlockLower
theorem _root_.solution {a g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (B : Fin a → Matrix (Fin g) (Fin g) ℤ) (s : Fin a → ℂ) (v : Fin g → ℝ) :
    v ⬝ᵥ (((τ + ∑ j, s j • (B j).map (fun x : ℤ => (x : ℂ))).map Complex.im) *ᵥ v)
      = v ⬝ᵥ ((τ.map Complex.im) *ᵥ v)
        + ∑ j, (s j).im * (v ⬝ᵥ ((B j).map (fun x : ℤ => (x : ℝ)) *ᵥ v)) := by
  have h : ((τ + ∑ j, s j • (B j).map (fun x : ℤ => (x : ℂ))).map Complex.im)
      = τ.map Complex.im + ∑ j, (s j).im • (B j).map (fun x : ℤ => (x : ℝ)) := by
    ext i k
    simp [Matrix.sum_apply, Complex.im_sum]
  rw [h, Matrix.add_mulVec, dotProduct_add, Matrix.sum_mulVec, dotProduct_sum']
  congr 1
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
end GlobalTheory.CompanionTheory.ChartBlockLower
