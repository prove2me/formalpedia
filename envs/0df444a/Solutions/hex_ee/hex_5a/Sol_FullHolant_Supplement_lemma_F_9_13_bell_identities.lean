-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_9_13_bell_identities
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:13:56.138139+00:00
-- url     : https://prove2.me/submissions/086e6e26-d6b8-4343-9396-790ed839c4ea

import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open Matrix

theorem solution :
    -- (F.52): Y₁₂ ⊗ Y₃₄ = X₁₄ ⊗ X₂₃ − X₁₃ ⊗ X₂₄ on all sixteen assignments
    (∀ a b c d : Fin 2,
      !![(0 : ℂ), 1; -1, 0] a b * !![(0 : ℂ), 1; -1, 0] c d =
        !![(0 : ℂ), 1; 1, 0] a d * !![(0 : ℂ), 1; 1, 0] b c -
          !![(0 : ℂ), 1; 1, 0] a c * !![(0 : ℂ), 1; 1, 0] b d) ∧
    -- (F.50): on the EO support (weight two), I₁₂ ⊗ I₃₄ = (X₁₃X₂₄ + X₁₄X₂₃ − X₁₂X₃₄)/2
    (∀ a b c d : Fin 2, a.val + b.val + c.val + d.val = 2 →
      !![(1 : ℂ), 0; 0, 1] a b * !![(1 : ℂ), 0; 0, 1] c d =
        (!![(0 : ℂ), 1; 1, 0] a c * !![(0 : ℂ), 1; 1, 0] b d +
          !![(0 : ℂ), 1; 1, 0] a d * !![(0 : ℂ), 1; 1, 0] b c -
          !![(0 : ℂ), 1; 1, 0] a b * !![(0 : ℂ), 1; 1, 0] c d) / 2) ∧
    -- X b X = ± b for the Bell signatures
    (!![(0 : ℂ), 1; 1, 0] * !![(1 : ℂ), 0; 0, 1] * !![(0 : ℂ), 1; 1, 0] = !![(1 : ℂ), 0; 0, 1] ∧
     !![(0 : ℂ), 1; 1, 0] * !![(0 : ℂ), 1; 1, 0] * !![(0 : ℂ), 1; 1, 0] = !![(0 : ℂ), 1; 1, 0] ∧
     !![(0 : ℂ), 1; 1, 0] * !![(0 : ℂ), 1; -1, 0] * !![(0 : ℂ), 1; 1, 0] = -!![(0 : ℂ), 1; -1, 0] ∧
     !![(0 : ℂ), 1; 1, 0] * !![(1 : ℂ), 0; 0, -1] * !![(0 : ℂ), 1; 1, 0] = -!![(1 : ℂ), 0; 0, -1] ∧
     !![(0 : ℂ), 1; -1, 0] * !![(0 : ℂ), 1; 1, 0] * !![(1 : ℂ), 0; 0, 1] = !![(1 : ℂ), 0; 0, -1]) ∧
    -- I is orthogonal to every anti-diagonal binary
    (∀ H : Matrix (Fin 2) (Fin 2) ℂ, H 0 0 = 0 → H 1 1 = 0 →
      ∑ x : Fin 2 × Fin 2, !![(1 : ℂ), 0; 0, 1] x.1 x.2 * H x.1 x.2 = 0) ∧
    -- the pairing is multiplicative on disconnected gadgets
    (∀ H G : Matrix (Fin 2) (Fin 2) ℂ,
      ∑ x : Fin 2 × Fin 2, ∑ y : Fin 2 × Fin 2,
          (H x.1 x.2 * G y.1 y.2) * (!![(0 : ℂ), 1; -1, 0] x.1 x.2 * !![(0 : ℂ), 1; -1, 0] y.1 y.2) =
        (∑ x : Fin 2 × Fin 2, H x.1 x.2 * !![(0 : ℂ), 1; -1, 0] x.1 x.2) *
          (∑ y : Fin 2 × Fin 2, G y.1 y.2 * !![(0 : ℂ), 1; -1, 0] y.1 y.2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b c d
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> norm_num
  · intro a b c d h
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp at h ⊢
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  · intro H h0 h1
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, h0, h1]
  · intro H G
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    ring
