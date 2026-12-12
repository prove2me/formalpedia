-- Prove2me | solution 1 for MindUploadLiterature.Constraints.unique_solvability
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:32:22.166569+00:00
-- url     : https://prove2.me/submissions/9f181ba3-5329-43c6-8bb9-258c3db921de

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Finiteness.Prod
import Definitions.hex_d8.hex_8d.Def_MLF_Constraints
open scoped BigOperators

open MindUploadLiterature.Constraints
theorem solution (e n m : ℕ) (B : Matrix (Fin e) (Fin n) ℝ)
    (w : Fin e → ℝ) (hw : ∀ k, 0 < w k) (C : Matrix (Fin m) (Fin n) ℝ) :
    (∀ rhs : (Fin n → ℝ) × (Fin m → ℝ),
      ∃! z : (Fin n → ℝ) × (Fin m → ℝ), System B w C z = rhs) ↔
    (Function.Injective (fun y : Fin m → ℝ => C.transpose.mulVec y) ∧
      ∀ x : Fin n → ℝ, B.mulVec x = 0 → C.mulVec x = 0 → x = 0) := by
  have ker (z : (Fin n → ℝ) × (Fin m → ℝ)) :
      System B w C z = 0 ↔ B.mulVec z.1 = 0 ∧ C.mulVec z.1 = 0 ∧ C.transpose.mulVec z.2 = 0 := by
    have energy (x : Fin n → ℝ) : dotProduct x ((Lap B w).mulVec x) =
        ∑ k, w k * ((B.mulVec x) k) ^ 2 := by
      rw [Lap, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      unfold dotProduct
      apply Finset.sum_congr rfl
      intro k _
      rw [Matrix.mulVec_diagonal, pow_two, mul_left_comm]
    have vanish (x : Fin n → ℝ) (h : B.mulVec x = 0) : (Lap B w).mulVec x = 0 := by
      rw [Lap, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
    constructor
    · intro hz
      have h₁ : (Lap B w).mulVec z.1 + C.transpose.mulVec z.2 = 0 := congrArg Prod.fst hz
      have h₂ : C.mulVec z.1 = 0 := congrArg Prod.snd hz
      have hs := congrArg (dotProduct z.1) h₁
      rw [dotProduct_add, Matrix.dotProduct_mulVec z.1 C.transpose,
        Matrix.vecMul_transpose, h₂, zero_dotProduct, add_zero, dotProduct_zero, energy] at hs
      have hB : B.mulVec z.1 = 0 := by
        funext k
        have h := (Finset.sum_eq_zero_iff_of_nonneg
          (fun i _ => mul_nonneg (hw i).le (sq_nonneg _))).mp hs k (Finset.mem_univ k)
        simpa only [mul_eq_zero, (hw k).ne', false_or, sq_eq_zero_iff, Pi.zero_apply] using h
      rw [vanish _ hB, zero_add] at h₁
      exact ⟨hB, h₂, h₁⟩
    · rintro ⟨hB, hC, hT⟩
      rw [System, vanish _ hB, hC, hT, zero_add]
      rfl
  let F : ((Fin n → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] ((Fin n → ℝ) × (Fin m → ℝ)) :=
    { toFun := System B w C
      map_add' := by
        intro u v
        apply Prod.ext <;> simp [System, Matrix.mulVec_add, add_add_add_comm]
      map_smul' := by
        intro a u
        apply Prod.ext <;> simp [System, Matrix.mulVec_smul, smul_add] }
  constructor
  · intro h
    have hinj : Function.Injective (System B w C) := by
      intro u v huv
      exact (h (System B w C v)).unique huv rfl
    constructor
    · intro u v huv
      have hpair : System B w C (0, u) = System B w C (0, v) := by
        simp only [System, huv]
      exact congrArg Prod.snd (hinj hpair)
    · intro x hx hcx
      have hpair : System B w C (x, 0) = 0 :=
        (ker _).mpr ⟨hx, hcx, Matrix.mulVec_zero _⟩
      have h0 : System B w C 0 = 0 := F.map_zero
      exact congrArg Prod.fst (hinj (hpair.trans h0.symm))
  · rintro ⟨hinjT, hcommon⟩
    have hzero (z : (Fin n → ℝ) × (Fin m → ℝ)) (hz : F z = 0) : z = 0 := by
      obtain ⟨hB, hC, hT⟩ := (ker z).mp hz
      exact Prod.ext (hcommon _ hB hC) (hinjT (hT.trans (Matrix.mulVec_zero _).symm))
    have hinj : Function.Injective F := by
      intro z z' heq
      exact sub_eq_zero.mp (hzero (z - z') (by rw [map_sub, heq, sub_self]))
    intro rhs
    obtain ⟨z, hz⟩ := LinearMap.surjective_of_injective hinj rhs
    exact ⟨z, hz, fun u hu => hinj (Eq.trans hu hz.symm)⟩
