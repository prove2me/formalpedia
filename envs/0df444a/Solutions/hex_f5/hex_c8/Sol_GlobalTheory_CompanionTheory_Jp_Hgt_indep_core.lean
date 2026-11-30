-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.Hgt.indep_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:57:25.450849+00:00
-- url     : https://prove2.me/submissions/0a4b7b88-9107-4a1d-be06-3fa76f35d9ea

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_b0.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Matrix
open scoped NNReal
namespace GlobalTheory.CompanionTheory.Jp.Hgt
variable {n : ℕ}
private theorem sum_Ix_eq_sum_inl_add_sum_inr {M : Type} [AddCommMonoid M] (f : GlobalTheory.CompanionTheory.Jp.Ix n → M) :
    ∑ x, f x = ∑ i, f (Sum.inl i) + ∑ i, f (Sum.inr i) := by
  first
  | exact Fintype.sum_sum_type f
  | exact (Fintype.sum_equiv (Equiv.refl _ : GlobalTheory.CompanionTheory.Jp.Ix n ≃ (Fin n ⊕ Fin n)) f f
      (fun _ => rfl)).trans (Fintype.sum_sum_type f)
private theorem eq_zero_of_vecMul_GL_eq_zero {ι R : Type} [Fintype ι] [DecidableEq ι]
    [CommRing R] (A : GL ι R) {x : ι → R} (h : x ᵥ* A.1 = 0) : x = 0 := by
  calc x = x ᵥ* (A.1 * (A⁻¹).1) := by rw [Units.mul_inv A, Matrix.vecMul_one]
    _ = 0 := by rw [← Matrix.vecMul_vecMul, h, Matrix.zero_vecMul]
private theorem eq_zero_of_vecMul_lowerLeftBlock_dBlk_eq_zero {R : Type} [CommRing R]
    (K : GL (GlobalTheory.CompanionTheory.Jp.Ix n) R) (x : Fin n → R) (h₁ : x ᵥ* GlobalTheory.CompanionTheory.Jp.lowerLeftBlock K = 0)
    (h₂ : x ᵥ* GlobalTheory.CompanionTheory.Jp.dBlk K = 0) : x = 0 := by
  have hy : (Sum.elim 0 x : GlobalTheory.CompanionTheory.Jp.Ix n → R) ᵥ* K.1 = 0 := by
    funext c
    rcases c with c | c
    · have h := congrFun h₁ c
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at h ⊢
      rw [sum_Ix_eq_sum_inl_add_sum_inr]
      simpa [GlobalTheory.CompanionTheory.Jp.lowerLeftBlock, Matrix.toBlocks₂₁] using h
    · have h := congrFun h₂ c
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at h ⊢
      rw [sum_Ix_eq_sum_inl_add_sum_inr]
      simpa [GlobalTheory.CompanionTheory.Jp.dBlk, Matrix.toBlocks₂₂] using h
  have h0 := eq_zero_of_vecMul_GL_eq_zero K hy
  funext j
  exact congrFun h0 (Sum.inr j)
section Lift
variable {O : Type} [CommRing O] [IsLocalRing O]
end Lift
section Field
variable {L : Type} [Field L]
end Field
section Main
variable {O L : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field L] [Algebra O L]
  [IsFractionRing O L]
end Main
end GlobalTheory.CompanionTheory.Jp.Hgt
end
end

set_option autoImplicit false
noncomputable section
open Matrix
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Hgt
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.Jp.Hgt
theorem _root_.solution {k : Type} [Field k] (K : GL (Ix n) k) (P R : GL (Fin n) k) (e : Fin n → k)
    (h : P.1 * dBlk K = diagonal e * R.1) (v : Fin n → Ix n → k)
    (hl : ∀ j c, e j = 0 → v j (Sum.inl c) = (P.1 * lowerLeftBlock K) j c)
    (hl' : ∀ j c, e j ≠ 0 → v j (Sum.inl c) = 0)
    (hr : ∀ j c, e j ≠ 0 → v j (Sum.inr c) = (P.1 * dBlk K) j c) : LinearIndependent k v := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h1 : ∀ j, e j = 0 → g j = 0 := by
    obtain ⟨y, hy⟩ : ∃ y : Fin n → k, ∀ j, y j = if e j = 0 then g j else 0 :=
      ⟨fun j => if e j = 0 then g j else 0, fun _ => rfl⟩
    have hyC : (y ᵥ* P.1) ᵥ* GlobalTheory.CompanionTheory.Jp.lowerLeftBlock K = 0 := by
      rw [Matrix.vecMul_vecMul]
      funext c
      have hc := congrFun hg (Sum.inl c)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc
      rw [Pi.zero_apply, ← hc]
      simp only [Matrix.vecMul, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : e j = 0
      · rw [hy j, if_pos hj, hl j c hj]
      · rw [hy j, if_neg hj, hl' j c hj, zero_mul, mul_zero]
    have hyD : (y ᵥ* P.1) ᵥ* GlobalTheory.CompanionTheory.Jp.dBlk K = 0 := by
      rw [Matrix.vecMul_vecMul, h]
      funext c
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Matrix.diagonal_mul]
      by_cases hj : e j = 0
      · rw [hj, zero_mul, mul_zero]
      · rw [hy j, if_neg hj, zero_mul]
    have hyP := eq_zero_of_vecMul_lowerLeftBlock_dBlk_eq_zero K _ hyC hyD
    have hy0 := eq_zero_of_vecMul_GL_eq_zero P hyP
    intro j hj
    have hyj := congrFun hy0 j
    rwa [Pi.zero_apply, hy j, if_pos hj] at hyj
  intro j
  by_cases hj : e j = 0
  · exact h1 j hj
  · have hz : (fun i => g i * e i) ᵥ* R.1 = 0 := by
      funext c
      have hc := congrFun hg (Sum.inr c)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc
      rw [Pi.zero_apply, ← hc]
      simp only [Matrix.vecMul, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : e i = 0
      · rw [h1 i hi, zero_mul, zero_mul, zero_mul]
      · rw [hr i c hi, h, Matrix.diagonal_mul]
        ring
    have hzj : g j * e j = 0 := congrFun (eq_zero_of_vecMul_GL_eq_zero R hz) j
    exact (mul_eq_zero.mp hzj).resolve_right hj
end GlobalTheory.CompanionTheory.Jp.Hgt
