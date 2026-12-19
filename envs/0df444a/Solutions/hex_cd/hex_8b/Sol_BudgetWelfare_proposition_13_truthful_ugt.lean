-- Prove2me | solution 1 for BudgetWelfare.proposition_13_truthful_ugt
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-18T13:43:06.899658+00:00
-- url     : https://prove2.me/submissions/98ae449c-864a-4b81-8fac-1b32b4cf1ebb

import Mathlib
import Definitions.hex_6a.hex_27.Def_BudgetWelfare_Axioms
import Definitions.hex_b3.hex_a1.Def_BudgetWelfare_UnanimousGroupTruthful

open BudgetWelfare

theorem solution (A : Mechanism) (hA : Truthful A) :
    UnanimousGroupTruthful A := by
  intro n m hn hm P N hN p' i hi
  classical
  have key : ∀ S : Finset (Fin n), S ⊆ N →
      utility P i (A (fun h => if h ∈ S then p' h else P h)) ≤ utility P i (A P) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      simp
    | insert j S hj ih =>
      intro hS
      have hjN : j ∈ N := hS (Finset.mem_insert_self j S)
      have ih' := ih (fun x hx => hS (Finset.mem_insert_of_mem hx))
      set Q : Profile n m := fun h => if h ∈ S then p' h else P h with hQ
      have hupd : (fun h => if h ∈ insert j S then p' h else P h) = Function.update Q j (p' j) := by
        funext h
        by_cases hh : h = j
        · subst hh; simp
        · simp [Function.update, hh, hQ, Finset.mem_insert]
      have hT := hA n m hn hm Q j (p' j)
      have hu : utility Q j = utility P i := by
        funext a
        unfold utility vote
        have : Q j = P i := by
          simp only [hQ, hj, if_false]
          exact hN j hjN i hi
        rw [this]
      rw [hu] at hT
      rw [hupd]
      exact le_trans hT ih'
  exact key N le_rfl
