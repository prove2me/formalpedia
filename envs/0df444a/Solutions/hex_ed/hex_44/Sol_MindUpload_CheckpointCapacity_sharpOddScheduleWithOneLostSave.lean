-- Prove2me | solution 1 for MindUpload.CheckpointCapacity.sharpOddScheduleWithOneLostSave
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:47:16.913692+00:00
-- url     : https://prove2.me/submissions/50d94e1b-3950-4c66-a5e8-f6d85f03a978

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Basic
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
open scoped BigOperators

theorem solution (n C B : ℕ) :
    let valid := fun (a : Fin (n+1) → ℕ) (b : Fin n → ℕ) =>
      (∀ j, a j ≤ C ∧ a j ≤ B) ∧ (∀ i, b i ≤ C ∧ b i ≤ B) ∧
      (∀ i, a i.castSucc + b i ≤ B ∧ b i + a i.succ ≤ B)
    let work := fun (a : Fin (n+1) → ℕ) (b : Fin n → ℕ) =>
      (∑ i : Fin n, (a i.castSucc + b i)) + a (Fin.last n)
    let cap := n * min B (2*C) + min B C
    (∀ a b, valid a b → work a b ≤ cap) ∧
    (∃ a b, valid a b ∧ work a b = cap) := by
  dsimp only
  constructor
  · intro a b h
    have hpair (i : Fin n) : a i.castSucc + b i ≤ min B (2*C) := by
      have ha := (h.1 i.castSucc).1
      have hb := (h.2.1 i).1
      have hab := (h.2.2 i).1
      omega
    have hsum : (∑ i : Fin n, (a i.castSucc + b i)) ≤ n * min B (2*C) := by
      calc
        (∑ i : Fin n, (a i.castSucc + b i)) ≤ ∑ _i : Fin n, min B (2*C) :=
          Finset.sum_le_sum (fun i _ => hpair i)
        _ = n * min B (2*C) := by simp
    have hlast : a (Fin.last n) ≤ min B C := by
      have hlast := h.1 (Fin.last n)
      omega
    exact Nat.add_le_add hsum hlast
  · let A := min B C
    let D := min B (2*C)
    have hAC : A ≤ C := by dsimp [A]; omega
    have hAB : A ≤ B := by dsimp [A]; omega
    have hAD : A ≤ D := by dsimp [A, D]; omega
    have hBC : D-A ≤ C := by dsimp [A, D]; omega
    have hBB : D-A ≤ B := by dsimp [A, D]; omega
    have hpair : A+(D-A) ≤ B := by dsimp [A, D]; omega
    have hpair' : D-A+A ≤ B := by omega
    refine ⟨(fun _ => A), (fun _ => D-A), ?_, ?_⟩
    · exact ⟨fun _ => ⟨hAC, hAB⟩, fun _ => ⟨hBC, hBB⟩,
        fun _ => ⟨hpair, hpair'⟩⟩
    · have hsum : A+(D-A) = D := by omega
      simp [hsum, A, D]
