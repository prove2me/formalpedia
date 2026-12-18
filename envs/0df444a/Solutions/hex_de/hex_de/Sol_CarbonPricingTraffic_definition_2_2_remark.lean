-- Prove2me | solution 1 for CarbonPricingTraffic.definition_2_2_remark
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:34:33.26349+00:00
-- url     : https://prove2.me/submissions/54e0305d-50a6-40c6-8b71-760859fd61ce

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution :
    (∀ (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow) (g : J → N.Flow → N.Flow)
        (B : J → ℝ), N.StrictlyImplementable τ g B → N.BudgetImplementable τ g B) ∧
    (∀ (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow) (g : J → N.Flow → N.Flow)
        (B : J → ℝ), N.BudgetImplementable τ g B → N.BudgetFeasible g B) ∧
    ∃ (N : Inst) (τ : N.Flow → N.Flow) (g : Unit → N.Flow → N.Flow) (B : Unit → ℝ),
      N.StrictlyImplementable τ g B ∧ ¬ N.StrictlyFeasible g B := by
  refine ⟨?_, ?_, ?_⟩
  · intro N J _ τ g B ⟨hB, price, hp, ⟨x, hx, hxB⟩, _⟩
    exact ⟨hB, x, ⟨price, hp, hx⟩, hxB⟩
  · intro N J _ τ g B ⟨hB, x, ⟨price, _, hx⟩, hxB⟩
    exact ⟨hB, x, hx.1, hxB⟩
  · let N : Inst := { I := Unit, P := fun _ => Unit, d := fun _ => 1, d_pos := fun _ => one_pos }
    have hfeas : ∀ x ∈ N.feasible, x ⟨(), ()⟩ = 1 := by
      intro x hx
      have := hx.2 ()
      simpa using this
    have htot : ∀ x ∈ N.feasible,
        Inst.totalExt (fun (_ : Unit) (_ : N.Flow) (_ : N.Path) => (1 : ℝ)) () x = 1 := by
      intro x hx
      simp only [Inst.totalExt, one_mul]
      have : (Finset.univ : Finset N.Path) = {⟨(), ()⟩} := by
        ext ⟨a, b⟩
        change Unit at a
        change Unit at b
        cases a; cases b; simp
      rw [this, Finset.sum_singleton, hfeas x hx]
    have x0feas : (fun _ => (1 : ℝ)) ∈ N.feasible := by
      refine ⟨fun _ => zero_le_one, fun i => ?_⟩
      simp [N]
    refine ⟨N, fun _ _ => 0, fun _ _ _ => 1, fun _ => 1, ?_, ?_⟩
    · refine ⟨fun _ => zero_le_one, fun _ => 0, fun _ => le_rfl, ⟨fun _ => 1, ?_, ?_⟩, ?_⟩
      · refine ⟨x0feas, fun i p q _ => ?_⟩
        have : p = q := Subsingleton.elim _ _
        subst this; exact le_rfl
      · intro j; rw [htot _ x0feas]
      · intro x hx j; rw [htot _ hx.1]
    · rintro ⟨_, x, hx, hlt⟩
      have := hlt ()
      rw [htot _ hx] at this
      exact lt_irrefl _ this
