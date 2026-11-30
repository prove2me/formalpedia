-- Prove2me | solution 1 for FourLayerPathGap.integrality_gap
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T11:31:14.894772+00:00
-- url     : https://prove2.me/submissions/71a1053f-6c08-4454-9e67-eb79934de1d0

import Definitions.hex_32.hex_24.Def_T69P07PathGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Fin

noncomputable section

open FourLayerPathGap

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

private def witness (w : Vertex) : ℝ :=
  if w.val = 0 ∨ w.val = 3 ∨ w.val = 4 ∨ w.val = 5 ∨ w.val = 6 then 1 / 2 else 0

local instance (s : Finset Vertex) : Decidable (IntegerFeasible s) := by
  unfold IntegerFeasible
  infer_instance

private theorem finite_lower_bound (s : Finset Vertex) (hs : IntegerFeasible s) : 3 ≤ s.card := by
  have all_cases : ∀ s : Finset Vertex, IntegerFeasible s → 3 ≤ s.card := by decide
  exact all_cases s hs

theorem solution : FourLayerPathGap.ClaimedIntegralityGap := by
  constructor
  · constructor
    · refine ⟨witness, ?_, ?_⟩
      · constructor
        · intro w
          fin_cases w <;> norm_num [witness]
        · intro p hp
          simp only [paths, Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            norm_num [PathWeight, witness, a, v, u, b, e, c, f, z, d]
      · norm_num [LPObjective, witness, Fin.sum_univ_succ]
    · intro x hx
      rcases hx with ⟨hbound, hp⟩
      have h₁ := hp ⟨a,u,f⟩ (by simp [paths])
      have h₂ := hp ⟨a,e,z⟩ (by simp [paths])
      have h₃ := hp ⟨v,b,f⟩ (by simp [paths])
      have h₄ := hp ⟨v,b,c⟩ (by simp [paths])
      have h₅ := hp ⟨e,c,d⟩ (by simp [paths])
      have h₆ := (hbound u).1
      have h₇ := (hbound z).1
      have h₈ := (hbound d).1
      simp only [PathWeight] at h₁ h₂ h₃ h₄ h₅
      simp only [LPObjective, Fin.sum_univ_succ, Fin.sum_univ_zero]
      change (5:ℝ)/2 ≤ x 0 + (x 1 + (x 2 + (x 3 + (x 4 + (x 5 + (x 6 + (x 7 + (x 8 + 0))))))))
      dsimp [a,v,u,b,e,c,f,z,d] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
      linarith
  · constructor
    · refine ⟨{a,v,c}, ?_, ?_⟩
      · simp [IntegerFeasible, paths, a, v, u, b, e, c, f, z, d]
      · have hc : ({a,v,c} : Finset Vertex).card = 3 := by decide
        change (({a,v,c} : Finset Vertex).card : ℝ) = 3
        exact_mod_cast hc
    · intro s hs
      have h := finite_lower_bound s hs
      change (3 : ℝ) ≤ (s.card : ℝ)
      exact_mod_cast h
