-- Prove2me | solution 1 for LinearSAT.linear_time_transfer
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-19T13:06:14.904704+00:00
-- url     : https://prove2.me/submissions/7ec3eb35-9289-404b-b23d-facf69f31fcc

import Definitions.hex_16.hex_1d.Def_LinearSAT_Models

open LinearSAT.Models

private theorem simulates_trans {F G H : Clock}
    (hFG : Simulates F G) (hGH : Simulates G H) : Simulates F H := by
  rcases hFG with ⟨k₁, hk₁, h₁f, h₁b⟩
  rcases hGH with ⟨k₂, hk₂, h₂f, h₂b⟩
  refine ⟨k₂ * k₁, Nat.mul_pos hk₂ hk₁, ?_, ?_⟩
  · intro x t b hF
    rw [Nat.mul_assoc]
    exact h₂f x (k₁ * t) b (h₁f x t b hF)
  · intro x t b hH
    rcases h₂b x t b hH with ⟨u, hG⟩
    exact h₁b x u b hG

theorem solution (A B : Model) (hB : Admissible B)
    (h : ∀ p : A.Code, Stable (A.run p) ∧ ∃ q : B.Code, Simulates (A.run p) (B.run q)) :
    Admissible A := by
  intro p
  rcases h p with ⟨hSt, q, hSim⟩
  rcases hB q with ⟨_, R, hRef, hSimR⟩
  exact ⟨hSt, R, hRef, simulates_trans hSim hSimR⟩
