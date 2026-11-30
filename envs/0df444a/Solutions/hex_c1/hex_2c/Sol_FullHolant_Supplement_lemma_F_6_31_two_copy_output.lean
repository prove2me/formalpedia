-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_31_two_copy_output
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:19:13.320874+00:00
-- url     : https://prove2.me/submissions/7ee7d8d2-ed67-4138-aa0b-82b3d4dd3edb

import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

theorem solution (σi σj σk : ℂ) :
    ∀ x₁ x₂ y₃ y₄ : Fin 2,
      ∑ a : Fin 2, ∑ b : Fin 2, (-1 : ℂ) ^ (a.val + b.val) *
        (fun (p q r s : Fin 2) =>
          if (p, q, r, s) = (1, 1, 0, 0) ∨ (p, q, r, s) = (0, 0, 1, 1) then σi
          else if (p, q, r, s) = (1, 0, 1, 0) ∨ (p, q, r, s) = (0, 1, 0, 1) then σj
          else if (p, q, r, s) = (1, 0, 0, 1) ∨ (p, q, r, s) = (0, 1, 1, 0) then σk
          else 0) x₁ x₂ a b *
        (fun (p q r s : Fin 2) =>
          if (p, q, r, s) = (1, 1, 0, 0) ∨ (p, q, r, s) = (0, 0, 1, 1) then σi
          else if (p, q, r, s) = (1, 0, 1, 0) ∨ (p, q, r, s) = (0, 1, 0, 1) then σj
          else if (p, q, r, s) = (1, 0, 0, 1) ∨ (p, q, r, s) = (0, 1, 1, 0) then σk
          else 0) a b y₃ y₄ =
      if x₁ = x₂ ∧ y₃ = y₄ then (if x₁ = y₃ then σi ^ 2 else 0)
      else if x₁ ≠ x₂ ∧ y₃ ≠ y₄ then
        (if x₁ = y₃ then -(σj ^ 2 + σk ^ 2) else -(2 * σj * σk))
      else 0 := by
  intro x₁ x₂ y₃ y₄
  fin_cases x₁ <;> fin_cases x₂ <;> fin_cases y₃ <;> fin_cases y₄ <;>
    simp [Fin.sum_univ_two] <;> ring
