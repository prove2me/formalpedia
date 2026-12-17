-- Prove2me | solution 1 for RealQT.lemma_A_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:40:54.201621+00:00
-- url     : https://prove2.me/submissions/dab5fd66-3cd1-43e3-b000-0157de91f3d2

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar
import Definitions.hex_f1.hex_83.Def_RealQT_nGamma
import Theorems.hex_7b.hex_cd.Thm_RealQT_proposition_B_3
import Theorems.hex_0f.hex_6f.Thm_RealQT_lemma_B_7

open scoped Kronecker Matrix ComplexOrder

open RealQT

/-- `(A ⊗ 1)(B ⊗ C) = AB ⊗ C`. -/
private lemma kron_one_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A B : Matrix α α ℝ) (C : Matrix β β ℝ) :
    (A ⊗ₖ (1 : Matrix β β ℝ)) * (B ⊗ₖ C) = (A * B) ⊗ₖ C := by
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- `(B ⊗ C)(A ⊗ 1) = BA ⊗ C`. -/
private lemma mul_kron_one {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A B : Matrix α α ℝ) (C : Matrix β β ℝ) :
    (B ⊗ₖ C) * (A ⊗ₖ (1 : Matrix β β ℝ)) = (B * A) ⊗ₖ C := by
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    (∀ n : ℕ, 1 ≤ n →
      nGamma n A = (Ibar n ⊗ₖ (1 : Matrix ι ι ℝ)) * nGamma n A ∧
      nGamma n A = nGamma n A * (Ibar n ⊗ₖ (1 : Matrix ι ι ℝ)) ∧
      nGamma n A = (Ibar n ⊗ₖ (1 : Matrix ι ι ℝ)) * nGamma n A * (Ibar n ⊗ₖ (1 : Matrix ι ι ℝ))) ∧
    (∀ k m : ℕ, 1 ≤ k →
      (Matrix.reindex (phaseAppend k m) (phaseAppend k m)
          (Jbar k ⊗ₖ (1 : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℝ)) ⊗ₖ (1 : Matrix ι ι ℝ)) *
          nGamma (k + m) A =
        (Jbar (k + m) ⊗ₖ (1 : Matrix ι ι ℝ)) * nGamma (k + m) A) := by
  constructor
  · intro n hn
    obtain ⟨⟨hI2, -, hJI, hIJ⟩, -⟩ := proposition_B_3 n hn
    -- left and right absorption of `Ī⁽ⁿ⁾ ⊗ 1`
    have hL : (Ibar n ⊗ₖ (1 : Matrix ι ι ℝ)) * nGamma n A = nGamma n A := by
      unfold nGamma
      rw [Matrix.mul_add, kron_one_mul, kron_one_mul, ← hI2, ← hIJ]
    have hR : nGamma n A * (Ibar n ⊗ₖ (1 : Matrix ι ι ℝ)) = nGamma n A := by
      unfold nGamma
      rw [Matrix.add_mul, mul_kron_one, mul_kron_one, ← hI2, ← hJI]
    refine ⟨hL.symm, hR.symm, ?_⟩
    rw [hL, hR]
  · intro k m hk
    have h7 := lemma_B_7 k m hk
    simp only at h7
    obtain ⟨-, ⟨hJJ, -⟩, -, ⟨hJI7, -⟩⟩ := h7
    obtain ⟨⟨-, -, hJI, -⟩, -⟩ := proposition_B_3 (k + m) (by omega)
    unfold nGamma
    rw [Matrix.mul_add, Matrix.mul_add, kron_one_mul, kron_one_mul, kron_one_mul, kron_one_mul,
      hJJ, hJI7, ← hJI]
