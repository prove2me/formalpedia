-- Prove2me | solution 1 for ManyBodyChirality.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:57:29.651386+00:00
-- url     : https://prove2.me/submissions/3c89e52e-73f3-4590-9db0-a249b09b801f

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_9a.hex_bf.Def_ManyBodyChirality_Purification

open Matrix
open scoped ComplexOrder

open ManyBodyChirality
/-- **Lemma 8 (Strong symmetry extension)** (arXiv:2606.20472v1, p. 32, eq. (119)). Let the
unitary `Q_A` be a strong symmetry of `ρ_A` (`Q_A ρ_A = ρ_A = ρ_A Q_A†`). Then for every state
`τ_{AR}` with `Tr_R τ_{AR} = ρ_A`, `Q_A ⊗ I_R` is a strong symmetry of `τ_{AR}`:
`(Q_A ⊗ I_R) τ_{AR} = τ_{AR} = τ_{AR} (Q_A ⊗ I_R)†`. -/
theorem solution {A R : Type} [Fintype A] [DecidableEq A] [Fintype R] [DecidableEq R]
    (ρA QA : Matrix A A ℂ) (hQ : IsStrongSym QA ρA)
    (τ : Matrix (A × R) (A × R) ℂ) (hτ : τ.PosSemidef) (hτr : τ.trace = 1)
    (hmarg : WildeQIT.partialTraceRight τ = ρA) :
    IsStrongSym (Matrix.kronecker QA (1 : Matrix R R ℂ)) τ := by
  obtain ⟨hU, hQρ, _⟩ := hQ
  unfold Matrix.kronecker
  set X : Matrix (A × R) (A × R) ℂ :=
    Matrix.kroneckerMap (· * ·) (QA - 1) (1 : Matrix R R ℂ) with hXdef
  have hK : Matrix.kroneckerMap (· * ·) QA (1 : Matrix R R ℂ) = X + 1 := by
    rw [hXdef]
    conv_lhs => rw [show QA = (QA - 1) + 1 by abel]
    rw [Matrix.add_kronecker, Matrix.one_kronecker_one]
  -- `Tr((M ⊗ 1) τ) = Tr(M Tr_R τ)`
  have htr : ∀ M : Matrix A A ℂ, (Matrix.kroneckerMap (· * ·) M (1 : Matrix R R ℂ) * τ).trace =
      (M * WildeQIT.partialTraceRight τ).trace := by
    intro M
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.one_apply, WildeQIT.partialTraceRight, Matrix.of_apply,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_comm]
  have hXX : Xᴴ * X = Matrix.kroneckerMap (· * ·) ((QA - 1)ᴴ * (QA - 1)) (1 : Matrix R R ℂ) := by
    rw [hXdef, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul]
  have htrace : (X * τ * Xᴴ).trace = 0 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hXX, htr, hmarg, Matrix.mul_assoc,
      Matrix.sub_mul, hQρ, Matrix.one_mul, sub_self, Matrix.mul_zero, Matrix.trace_zero]
  have hM : X * τ * Xᴴ = 0 := (hτ.mul_mul_conjTranspose_same X).trace_eq_zero_iff.mp htrace
  have hτX : τ * Xᴴ = 0 := by
    ext i j
    have hv : τ *ᵥ (Xᴴ *ᵥ Pi.single j 1) = 0 := by
      apply (hτ.dotProduct_mulVec_zero_iff _).mp
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hM, Matrix.zero_mulVec,
        dotProduct_zero]
    have := congrFun hv i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at this
    simpa using this
  have hXτ : X * τ = 0 := by
    have := congrArg Matrix.conjTranspose hτX
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hτ.1.eq,
      Matrix.conjTranspose_zero] at this
  have hmain : Matrix.kroneckerMap (· * ·) QA (1 : Matrix R R ℂ) * τ = τ := by
    rw [hK, Matrix.add_mul, hXτ, zero_add, Matrix.one_mul]
  refine ⟨?_, hmain, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
    rw [Matrix.star_eq_conjTranspose] at hU ⊢
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, hU,
      Matrix.one_mul, Matrix.one_kronecker_one]
  · have := congrArg Matrix.conjTranspose hmain
    rwa [Matrix.conjTranspose_mul, hτ.1.eq] at this
