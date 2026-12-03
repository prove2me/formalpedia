-- Prove2me | solution 1 for MindUploadCheckpoint.exact_resume_and_binary_checkpoint_injective
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-03T04:58:35.582601+00:00
-- url     : https://prove2.me/submissions/869c01be-eb22-49cb-a066-0753a4789c2f

import Lean

theorem solution
    (d : Nat) :
    (∀ (S U : Type) (step : S → S → U → S)
      (x y : Nat → S) (u : Nat → U),
      (∀ t, x (t + d + 1) = step (x (t + d)) (x t) (u t)) →
      (∀ t, y (t + d + 1) = step (y (t + d)) (y t) (u t)) →
      (∀ i, i ≤ d → x i = y i) →
      ∀ i, x i = y i) ∧
    (∀ (C : Type) (encode : (Fin (d + 1) → Bool) → C)
      (future : C → Fin (d + 1) → Bool),
      (∀ (h : Fin (d + 1) → Bool) (x : Nat → Bool),
        (∀ i : Fin (d + 1), x i.val = h i) →
        (∀ t, x (t + d + 1) = x t) →
        ∀ i : Fin (d + 1), future (encode h) i = x (i.val + d + 1)) →
      ∀ h₁ h₂, encode h₁ = encode h₂ → h₁ = h₂) := by
  constructor
  · intro S U step x y u hx hy hinit i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases hi : i ≤ d
      · exact hinit _ hi
      · let t := i - (d + 1)
        have ht : t + d + 1 = i := by dsimp [t]; omega
        rw [← ht, hx, hy, ih (t+d) (by omega), ih t (by omega)]
  · intro C encode future hf
    have recovers (h : Fin (d + 1) → Bool) : future (encode h) = h := by
      let x (t : Nat) := h ⟨t % (d+1), Nat.mod_lt _ (Nat.zero_lt_succ _)⟩
      have start (i : Fin (d+1)) : x i.val = h i := by simp [x, Nat.mod_eq_of_lt i.isLt]
      have step (t : Nat) : x (t + d + 1) = x t := by simp [x, Nat.add_assoc]
      funext i
      exact (hf h x start step i).trans ((step i.val).trans (start i))
    intro h₁ h₂ he
    rw [← recovers h₁, he, recovers]
