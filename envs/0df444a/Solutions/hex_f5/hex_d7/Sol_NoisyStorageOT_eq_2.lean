-- Prove2me | solution 1 for NoisyStorageOT.eq_2
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T19:01:27.386077+00:00
-- url     : https://prove2.me/submissions/fa0ac03b-e5bb-43fc-a9cc-4639617ce5c2

import Definitions.hex_2c.hex_c5.Def_NoisyStorageOT_CQ
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator

open Matrix NoisyStorageOT
open scoped MatrixOrder Kronecker ComplexOrder
noncomputable section

private theorem tr_sub {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix I I ℂ) (e : J ≃ I) :
    WildeQIT.traceNorm (A.submatrix e e) = WildeQIT.traceNorm A := by
  let B := CFC.sqrt (Aᴴ*A)
  have pos : 0 ≤ B := CFC.sqrt_nonneg _
  have h : CFC.sqrt ((A.submatrix e e)ᴴ * A.submatrix e e) = B.submatrix e e := by
    apply CFC.sqrt_unique
    · rw [submatrix_mul_equiv,conjTranspose_submatrix,submatrix_mul_equiv]
      exact congrArg (fun M : Matrix I I ℂ => M.submatrix e e)
        (CFC.sqrt_mul_sqrt_self (Aᴴ*A) (posSemidef_conjTranspose_mul_self A).nonneg)
    · exact (pos.posSemidef.submatrix _).nonneg
  simp only [WildeQIT.traceNorm,h]
  exact congrArg Complex.re (e.sum_comp (fun i => B i i))


private def deviation {X I : Type} [Fintype X] [DecidableEq X] (σ : X → Matrix I I ℂ) :
    Matrix (X × I) (X × I) ℂ :=
  (((Fintype.card X : ℂ)⁻¹) • (1 : Matrix X X ℂ)) ⊗ₖ marginalE σ - cqOperator σ

private theorem dev_entry {X I : Type} [Fintype X] [DecidableEq X] (σ : X → Matrix I I ℂ)
    (x y : X) (i j : I) :
    deviation σ (x,i) (y,j) = if x = y then
      (Fintype.card X : ℂ)⁻¹ * (∑ a, σ a i j) - σ x i j else 0 := by
  by_cases h : x = y <;>
    simp [deviation,marginalE,cqOperator, Matrix.kroneckerMap_apply,
      h, Matrix.sum_apply]


-- The absolute value of A tensor a positive density operator is |A| tensor that operator.
private theorem norm_tensor_density {I D : Type} [Fintype I] [DecidableEq I] [Fintype D]
    [DecidableEq D] (A : Matrix I I ℂ) (ρ : Matrix D D ℂ) (hρ : WildeQIT.IsDensityOperator ρ) :
    WildeQIT.traceNorm (A ⊗ₖ ρ) = WildeQIT.traceNorm A := by
  let B := CFC.sqrt (Aᴴ*A)
  have pos : 0 ≤ B := CFC.sqrt_nonneg _
  have h : CFC.sqrt ((A ⊗ₖ ρ)ᴴ * (A ⊗ₖ ρ)) = B ⊗ₖ ρ := by
    apply CFC.sqrt_unique
    · rw [conjTranspose_kronecker,hρ.1.isHermitian.eq,← mul_kronecker_mul,← mul_kronecker_mul]
      exact congrArg (fun M : Matrix I I ℂ => M ⊗ₖ (ρ*ρ))
        (CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self A).nonneg)
    · exact (pos.posSemidef.kronecker hρ.1).nonneg
  simp only [WildeQIT.traceNorm,h,trace_kronecker,hρ.2,mul_one,B]


theorem solution {𝒳 E D : Type} [Fintype 𝒳] [DecidableEq 𝒳] [Fintype E] [DecidableEq E]
    [Fintype D] [DecidableEq D] (σ : 𝒳 → Matrix E E ℂ) (_hσ : IsCQState σ)
    (ρD : Matrix D D ℂ) (hρD : WildeQIT.IsDensityOperator ρD) :
    nonUniformity (fun x => σ x ⊗ₖ ρD) = nonUniformity σ := by
  let e := (Equiv.prodAssoc 𝒳 E D).symm
  have h : deviation (fun x => σ x ⊗ₖ ρD) = (deviation σ ⊗ₖ ρD).submatrix e e := by
    ext ⟨x,i,k⟩ ⟨y,j,l⟩
    change deviation _ (x,(i,k)) (y,(j,l)) = deviation σ (x,i) (y,j) * ρD k l
    simp only [dev_entry, Matrix.kroneckerMap_apply]
    split_ifs
    · rw [← Finset.sum_mul]
      ring
    · simp
  change (1/2:ℝ) * WildeQIT.traceNorm (deviation _) = (1/2:ℝ) * WildeQIT.traceNorm (deviation σ)
  rw [h,tr_sub,norm_tensor_density _ _ hρD]

