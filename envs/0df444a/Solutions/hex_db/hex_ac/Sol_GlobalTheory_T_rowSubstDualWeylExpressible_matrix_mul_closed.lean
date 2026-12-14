-- Prove2me | solution 1 for GlobalTheory.T.rowSubstDualWeylExpressible_matrix_mul_closed
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:36:00.559657+00:00
-- url     : https://prove2.me/submissions/97750c18-4a5b-424d-a581-7fd2a4268f5e

import Mathlib
import Definitions.hex_d5.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowSubstDualWeylExpressibleMatrixMulClosed
import Mathlib
import Definitions.hex_57.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowSubst
import Definitions.hex_f0.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowSubstDualWeylExpressibleMatrixMulClosedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility GlobalTheory.GenCoef
set_option maxHeartbeats 1000000

theorem solution : ∀ (O : Type) [CommRing O] (N : ℕ) (ν : Fin N → ℕ) (R : Type) [CommRing R] [Algebra O R] (Y Y' : Matrix (Fin N) (Fin N) R), Expr O N ν R Y → Expr O N ν R Y' → Expr O N ν R (Y * Y') := by
  intro O _ N ν R _ _ Y Y' hY hY'
  obtain ⟨n, r, p, hp, hYf⟩ := hY
  obtain ⟨m, s, q, hq, hY'f⟩ := hY'
  let φ : MvPolynomial (Fin N × Fin N) R →ₐ[R] MvPolynomial (Fin N × Fin N) R :=
    MvPolynomial.aeval fun v => ∑ b : Fin N, MvPolynomial.C (Y' v.1 b) * MvPolynomial.X (b, v.2)
  have hφC : ∀ x : R, φ (MvPolynomial.C x) = MvPolynomial.C x := by
    intro x
    show MvPolynomial.aeval _ (MvPolynomial.C x) = _
    rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  have hφX : ∀ v : Fin N × Fin N,
      φ (MvPolynomial.X v) = ∑ b : Fin N, MvPolynomial.C (Y' v.1 b) * MvPolynomial.X (b, v.2) := by
    intro v
    show MvPolynomial.aeval _ (MvPolynomial.X v) = _
    rw [MvPolynomial.aeval_X]
  have hRC : ∀ (Z : Matrix (Fin N) (Fin N) R) (a : O),
      GlobalTheory.GenCoef.rowSubst O N R Z (MvPolynomial.C a) = MvPolynomial.C (algebraMap O R a) := by
    intro Z a
    show MvPolynomial.aeval _ (MvPolynomial.C a) = _
    rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_apply]
  have hRX : ∀ (Z : Matrix (Fin N) (Fin N) R) (v : Fin N × Fin N),
      GlobalTheory.GenCoef.rowSubst O N R Z (MvPolynomial.X v) =
        ∑ b : Fin N, MvPolynomial.C (Z v.1 b) * MvPolynomial.X (b, v.2) := by
    intro Z v
    show MvPolynomial.aeval _ (MvPolynomial.X v) = _
    rw [MvPolynomial.aeval_X]
  have key1 : ∀ f : MvPolynomial (Fin N × Fin N) O,
      GlobalTheory.GenCoef.rowSubst O N R (Y * Y') f = φ (GlobalTheory.GenCoef.rowSubst O N R Y f) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a => rw [hRC, hRC, hφC]
    | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
    | mul_X f v hf =>
      rw [map_mul, map_mul, map_mul, hf, hRX, hRX, map_sum]
      congr 1
      simp only [map_mul, hφC, hφX, Matrix.mul_apply, map_sum, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
  have key2 : ∀ g : MvPolynomial (Fin N × Fin N) O,
      φ (MvPolynomial.map (algebraMap O R) g) = GlobalTheory.GenCoef.rowSubst O N R Y' g := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.map_C, hφC, hRC]
    | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
    | mul_X f v hf => rw [map_mul, map_mul, map_mul, hf, MvPolynomial.map_X, hφX, hRX]
  refine ⟨n * m, fun k => r (finProdFinEquiv.symm k).1 * s (finProdFinEquiv.symm k).2,
    fun k => q (finProdFinEquiv.symm k).2 * p (finProdFinEquiv.symm k).1, ?_, ?_⟩
  · intro k
    exact Subalgebra.mul_mem _ (hq _) (hp _)
  · intro f
    rw [key1, hYf f, map_sum, ← finProdFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, key2, hY'f, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul, Module.End.mul_apply]
