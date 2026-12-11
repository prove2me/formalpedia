-- Prove2me | solution 1 for FuchsThesis.Broadcast.eq_4_55
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-10T19:57:56.025832+00:00
-- url     : https://prove2.me/submissions/2b6dcdd6-e825-4ce2-8a0d-67440d0a61db

import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.Tactic
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Theorems.hex_61.hex_59.Thm_GlobalTheory_T_commuting_hermitian_simultaneous_diag

open Matrix WildeQIT
open scoped Matrix Kronecker ComplexOrder

private theorem broadcast_joint_basis {n : Type} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) (hc : A*B=B*A) :
    ∃ U : Matrix.unitaryGroup n ℂ, ∀ X ∈ ({A,B} : Set (Matrix n n ℂ)),
      ((U : Matrix n n ℂ)ᴴ * X * U).IsDiag := by
  classical
  let e := Fintype.equivFin n
  let F := Matrix.reindexAlgEquiv ℂ ℂ e
  let s : Set (Matrix (Fin (Fintype.card n)) _ ℂ) := {F A,F B}
  have hHerm (X : Matrix (Fin (Fintype.card n)) _ ℂ) (hX : X ∈ s) : Xᴴ=X := by
    rcases (show X = F A ∨ X = F B by simpa [s] using hX) with rfl | rfl
    · exact congrArg F hA.eq
    · exact congrArg F hB.eq
  have hComm (X) (hx : X ∈ s) (Y) (hy : Y ∈ s) : X*Y=Y*X := by
    have h := congrArg F hc
    simp only [map_mul] at h
    rcases (show X = F A ∨ X = F B by simpa [s] using hx) with rfl | rfl <;>
      rcases (show Y = F A ∨ Y = F B by simpa [s] using hy) with rfl | rfl <;> solve | rfl | exact h | exact h.symm
  obtain ⟨V,hV,hd⟩ := GlobalTheory.T.commuting_hermitian_simultaneous_diag s hHerm hComm
  have hU : F.symm V ∈ Matrix.unitaryGroup n ℂ := by
    rw [Matrix.mem_unitaryGroup_iff] at hV ⊢
    change F.symm V * F.symm (star V) = 1
    rw [← map_mul,hV,map_one]
  refine ⟨⟨F.symm V,hU⟩, ?_⟩
  intro X hX
  have hm : F X ∈ s := by
    rcases (show X=A ∨ X=B by simpa using hX) with rfl | rfl <;> simp [s]
  have hdiag := hd _ hm
  have hip : ((F.symm V)ᴴ * X * F.symm V) = F.symm (Vᴴ * F X * V) := by
    rw [map_mul,map_mul,F.symm_apply_apply];rfl
  change ((F.symm V)ᴴ * X * F.symm V).IsDiag
  rw [hip]
  intro i j hij
  exact hdiag (e.injective.ne hij)

private theorem broadcast_diagonal_copy {n : Type} [Fintype n] [DecidableEq n]
    (b : n) (V : unitaryGroup n ℂ) :
    ∃ U : Matrix.unitaryGroup (n×n) ℂ, ∀ X : Matrix n n ℂ,
      ((V : Matrix n n ℂ)ᴴ * X * V).IsDiag →
        partialTraceLeft ((U : Matrix (n×n) (n×n) ℂ) * (X ⊗ₖ single b b (1:ℂ)) * (U : Matrix (n×n) (n×n) ℂ)ᴴ) = X ∧
        partialTraceRight ((U : Matrix (n×n) (n×n) ℂ) * (X ⊗ₖ single b b (1:ℂ)) * (U : Matrix (n×n) (n×n) ℂ)ᴴ) = X := by
  classical
  let f : Equiv.Perm (n×n) := Equiv.prodCongrRight fun i => Equiv.swap b i
  let C := f.permMatrix ℂ
  have hC : C ∈ unitaryGroup (n×n) ℂ := by
    rw [mem_unitaryGroup_iff]; change f.permMatrix ℂ * (f.permMatrix ℂ)ᴴ = 1
    rw [conjTranspose_permMatrix,← permMatrix_mul, inv_mul_cancel,permMatrix_one]
  have hCproj (i : n) :
      C * single (i,b) (i,b) (1:ℂ) * Cᴴ = single (i,i) (i,i) (1:ℂ) := by
    change f.permMatrix ℂ * _ * (f.permMatrix ℂ)ᴴ = _
    rw [conjTranspose_permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    change (single (i,b) (i,b) (1:ℂ)).submatrix f f = _
    rw [submatrix_single_equiv]
    simp [f, Equiv.prodCongrRight_symm]
  let W : Matrix n n ℂ := V
  have hW1 : Wᴴ*W=1 := mem_unitaryGroup_iff'.mp V.property
  have hW2 : W*Wᴴ=1 := mem_unitaryGroup_iff.mp V.property
  let U := (W ⊗ₖ W) * C * (Wᴴ ⊗ₖ (1 : Matrix n n ℂ))
  have hU : U ∈ unitaryGroup (n×n) ℂ := by
    apply (unitaryGroup (n×n) ℂ).mul_mem
    · apply (unitaryGroup (n×n) ℂ).mul_mem _ hC
      rw [mem_unitaryGroup_iff]; change (W⊗ₖW)*(W⊗ₖW)ᴴ=1
      rw [conjTranspose_kronecker,← mul_kronecker_mul,hW2,one_kronecker_one]
    · rw [mem_unitaryGroup_iff]; change (Wᴴ⊗ₖ(1:Matrix n n ℂ))*(Wᴴ⊗ₖ(1:Matrix n n ℂ))ᴴ=1
      simp [conjTranspose_kronecker,← mul_kronecker_mul,hW1]
  refine ⟨⟨U,hU⟩, ?_⟩
  intro X hXdiag
  let K := Wᴴ * X * W
  let d := K.diag
  let E (i : n) := single i i (1:ℂ)
  let p (i : n) := W * E i * Wᴴ
  have hxsum : ∑ i, d i • p i = X := by
    calc
      _ = W * (∑ i, single i i (d i)) * Wᴴ := by
        have hcoeff (i : n) : single i i (d i) = d i • E i := by simp [E,smul_single]
        simp only [hcoeff,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,p]
      _ = W * K * Wᴴ := by rw [sum_single_eq_diagonal,hXdiag.diagonal_diag]
      _ = X := by dsimp only [K];rw [← mul_assoc W,← mul_assoc W,hW2,one_mul,mul_assoc,hW2,mul_one]
  have haction (i : n) : U * (p i ⊗ₖ E b) * Uᴴ = p i ⊗ₖ p i := by
    let G := W⊗ₖW
    let D := Wᴴ⊗ₖ(1 : Matrix n n ℂ)
    have hD : D * (p i ⊗ₖ E b) * Dᴴ = E i ⊗ₖ E b := by
      simp only [D,conjTranspose_kronecker,conjTranspose_conjTranspose,conjTranspose_one,
        ← mul_kronecker_mul,one_mul,mul_one,p]
      rw [← mul_assoc Wᴴ,← mul_assoc Wᴴ,hW1,one_mul,mul_assoc,hW1,mul_one]
    calc
      _ = G * (C * (D * (p i ⊗ₖ E b) * Dᴴ) * Cᴴ) * Gᴴ := by
        simp only [U,G,D,conjTranspose_mul,mul_assoc]
      _ = G * (E i ⊗ₖ E i) * Gᴴ := by
        rw [hD]; simp only [E,single_kronecker_single,one_mul,hCproj]
      _ = p i ⊗ₖ p i := by rw [show G = W⊗ₖW from rfl,conjTranspose_kronecker,← mul_kronecker_mul,← mul_kronecker_mul]
  have htr (i : n) : (p i).trace = 1 := by
    rw [show p i = W * E i * Wᴴ from rfl,trace_mul_cycle,hW1,one_mul]
    simp [E,Matrix.trace,Matrix.single,diag_apply]
  have hsumk : (∑ i, d i • p i) ⊗ₖ E b = ∑ i, d i • (p i ⊗ₖ E b) := by
    ext ⟨a,u⟩ ⟨c,v⟩
    simp only [kronecker_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul,mul_assoc]
  have hXout : U * (X ⊗ₖ E b) * Uᴴ = ∑ i, d i • (p i ⊗ₖ p i) := by
    rw [← hxsum,hsumk]
    simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,haction]
  change partialTraceLeft (U*(X⊗ₖE b)*Uᴴ) = X ∧ partialTraceRight (U*(X⊗ₖE b)*Uᴴ) = X
  rw [hXout]
  constructor
  · ext a c
    change ∑ k, (∑ i, d i • (p i ⊗ₖ p i)) (k,a) (k,c) = X a c
    rw [← hxsum];simp only [Matrix.sum_apply,Matrix.smul_apply,kronecker_apply,smul_eq_mul]
    rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro i _
    calc _ = d i * (p i).trace * p i a c := by simp [Matrix.trace,diag_apply,Finset.mul_sum,Finset.sum_mul,mul_assoc]
         _ = _ := by rw [htr,mul_one]
  · ext a c
    change ∑ k, (∑ i, d i • (p i ⊗ₖ p i)) (a,k) (c,k) = X a c
    rw [← hxsum];simp only [Matrix.sum_apply,Matrix.smul_apply,kronecker_apply,smul_eq_mul]
    rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro i _
    calc _ = (d i * p i a c) * (p i).trace := by simp [Matrix.trace,diag_apply,Finset.mul_sum,mul_assoc]
         _ = _ := by rw [htr,mul_one]

theorem solution {n : Type} [Fintype n] [DecidableEq n] (ρ0 ρ1 : Matrix n n ℂ)
    (hρ0 : WildeQIT.IsDensityOperator ρ0) (hρ1 : WildeQIT.IsDensityOperator ρ1)
    (hcomm : ρ0 * ρ1 = ρ1 * ρ0) :
    ∃ (Sig : Matrix n n ℂ) (U : Matrix (n × n) (n × n) ℂ),
      WildeQIT.IsDensityOperator Sig ∧ U ∈ Matrix.unitaryGroup (n × n) ℂ ∧
      ∀ ρ ∈ ({ρ0, ρ1} : Set (Matrix n n ℂ)),
        WildeQIT.partialTraceLeft (U * (ρ ⊗ₖ Sig) * Uᴴ) = ρ ∧
        WildeQIT.partialTraceRight (U * (ρ ⊗ₖ Sig) * Uᴴ) = ρ := by
  classical
  cases isEmpty_or_nonempty n with
  | inl he =>
    have := hρ0.2
    simp [Matrix.trace] at this
  | inr hn =>
    let b := Classical.choice hn
    obtain ⟨V,hV⟩ := broadcast_joint_basis ρ0 ρ1 hρ0.1.isHermitian hρ1.1.isHermitian hcomm
    obtain ⟨U,hU⟩ := broadcast_diagonal_copy b V
    refine ⟨single b b 1,U,⟨?_,?_⟩,U.property,fun X hX => hU X (hV X hX)⟩
    · rw [← diagonal_single]
      apply PosSemidef.diagonal
      intro i
      by_cases hi : i=b <;> simp [hi]
    · simp [Matrix.trace,Matrix.single,diag_apply]
