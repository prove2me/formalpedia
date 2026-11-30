-- Prove2me | solution 1 for LeastSquares.euclidean_norm_eq_sqrt_n_mul_empiricalNorm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:34:02.792974+00:00
-- url     : https://prove2.me/submissions/fadd1638-a2af-4a66-884e-24de4275dfa0

import Definitions.hex_ea.hex_ec.Def_SLT_LeastSquares_BasicInequality
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_45.hex_dc.Def_SLT_LeastSquares_CriticalRadius
import Definitions.hex_88.hex_db.Def_SLT_GaussianLipConcen
import Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm


set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {n : ℕ} {X : Type*}
namespace LeastSquares
theorem _root_.solution (hn : 0 < n) (g : X → ℝ) (x : Fin n → X) :
    Real.sqrt (∑ i, (g (x i))^2) = Real.sqrt n * empiricalNorm n (fun i => g (x i)) := by
  unfold empiricalNorm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  -- RHS = √n * √(n⁻¹ * ∑ g²) = √(n * (n⁻¹ * ∑ g²)) = √(∑ g²) = LHS
  symm
  rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
  congr 1
  have h_sum_nonneg : 0 ≤ ∑ k : Fin n, (fun i => g (x i)) k ^ 2 :=
    sum_nonneg (fun i _ => sq_nonneg _)
  field_simp
end LeastSquares
