-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_A_8_exchange_facts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:37:23.077129+00:00
-- url     : https://prove2.me/submissions/c7f25a88-798e-4738-a54e-5c38ecdd89bc

import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination

theorem solution :
    (∀ S : Finset (Fin 8), S.card = 4 → ∀ p ∈ S, ∀ q ∉ S,
      (∀ b : Fin 3, Even (S.filter (fun t => t.val.testBit b.val)).card) →
      ¬ ∀ b : Fin 3, Even ((insert q (S.erase p)).filter (fun t => t.val.testBit b.val)).card) ∧
    (∀ S : Finset (Fin 8), S.card = 4 → ∀ p ∈ S, ∀ q ∉ S,
      ¬ (∀ b : Fin 3, Even (S.filter (fun t => t.val.testBit b.val)).card) →
      ((¬ ∀ b : Fin 3, Even ((insert q (S.erase p)).filter (fun t => t.val.testBit b.val)).card) ↔
        ¬ ∀ b : Fin 3, (¬ Even (S.filter (fun t => t.val.testBit b.val)).card ↔
            (p.val ^^^ q.val).testBit b.val))) ∧
    (¬ (∀ b : Fin 3, Even (({0, 1, 2, 4} : Finset (Fin 8)).filter (fun t => t.val.testBit b.val)).card) ∧
     ¬ (∀ b : Fin 3, Even (({0, 1, 2, 5} : Finset (Fin 8)).filter (fun t => t.val.testBit b.val)).card) ∧
     ¬ (∀ b : Fin 3, Even (({0, 2, 4, 5} : Finset (Fin 8)).filter (fun t => t.val.testBit b.val)).card) ∧
     ({0, 1, 2, 5} : Finset (Fin 8)) = insert 5 (({0, 1, 2, 4} : Finset (Fin 8)).erase 4) ∧
     ({0, 2, 4, 5} : Finset (Fin 8)) = insert 4 (({0, 1, 2, 5} : Finset (Fin 8)).erase 1) ∧
     ({0, 1, 2, 4} : Finset (Fin 8)) = insert 1 (({0, 2, 4, 5} : Finset (Fin 8)).erase 5)) ∧
    (∀ c₀ c₁ c₂ : ℂ, c₁ = -c₀ → c₂ = -c₁ → c₀ = -c₂ → c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0) ∧
    (∀ p q : Fin 8, p ≠ q → ∃ S : Finset (Fin 8), S.card = 4 ∧
      (∀ b : Fin 3, Even (S.filter (fun t => t.val.testBit b.val)).card) ∧ p ∈ S ∧ q ∉ S) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
  intro c₀ c₁ c₂ h₁ h₂ h₀
  have h : (2 : ℂ) * c₀ = 0 := by linear_combination h₀ - h₂ + h₁
  have hc : c₀ = 0 := (mul_eq_zero.mp h).resolve_left two_ne_zero
  refine ⟨hc, ?_, ?_⟩
  · rw [h₁, hc, neg_zero]
  · rw [h₂, h₁, hc, neg_zero, neg_zero]
