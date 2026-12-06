-- Prove2me | solution 1 for PhaseCut.Stable.Vpar_isMin14
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:45:04.22159+00:00
-- url     : https://prove2.me/submissions/12248a71-9c28-4de4-8bc6-9d004873d73d

import Mathlib
import Definitions.hex_c3.hex_a8.Def_PhaseCut_Stable_Defs
namespace PhaseCut.Stable

open Matrix
open scoped ComplexOrder


open scoped Matrix MatrixOrder ComplexOrder
private lemma projectorHerm {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℂ) : (projRange A)ᴴ = projRange A := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]; simp only [projRange,LinearEquiv.apply_symm_apply]
  exact (LinearMap.range A.toEuclideanLin).starProjection_isSymmetric.adjoint_eq

/-- **`V^∥_PC` minimizes (14)**, proof of Theorem 4.7 (p. 14). For every `V_PC ⪰ 0` and `s ≥ 1`, with
`b_{n,PL,i} = √(V^∥_{PC,ii}) − |Ax₀|ᵢ`, the matrix `V^∥_PC` minimizes (14) for `b = |Ax₀| + b_{n,PL}`. -/
theorem _root_.solution {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℂ) (s : ℝ) (hs : 1 ≤ s)
    (x₀ : Fin p → ℂ) (VPC : Matrix (Fin n) (Fin n) ℂ) (hV : VPC.PosSemidef) :
    IsMin14 A s (absAx A x₀ + fun i => Real.sqrt (Vpar A VPC i i).re - absAx A x₀ i)
      (Vpar A VPC) := by
  classical
  have hp : (Vpar A VPC).PosSemidef := by simpa only [Vpar,projectorHerm] using hV.mul_mul_conjTranspose_same (projRange A)
  refine ⟨hp,⟨hp.1,?_⟩,?_⟩
  · intro x hx
    simp [Vpar,←Matrix.mulVec_mulVec,hx]
  · intro W hW hf
    have hs0 : s ≠ 0 := by linarith
    have diag (i) : 0 ≤ (Vpar A VPC i i).re := (Complex.nonneg_iff.mp hp.diag_nonneg).1
    simp only [lsDist,Pi.add_apply,add_sub_cancel,Real.sq_sqrt (diag _),sub_self,abs_zero,Real.zero_rpow hs0,Finset.sum_const_zero,Real.zero_rpow (one_div_ne_zero hs0)]
    positivity
end PhaseCut.Stable
