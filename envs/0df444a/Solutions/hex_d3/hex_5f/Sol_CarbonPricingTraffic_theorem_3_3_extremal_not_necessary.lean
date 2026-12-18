-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_3_3_extremal_not_necessary
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:06:11.438016+00:00
-- url     : https://prove2.me/submissions/2643d122-fe2a-41ff-80fa-1e939b84d755

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution :
    ∃ (N : Inst) (τ : N.Flow → N.Flow) (g0 : N.Path → ℝ) (B : Unit → ℝ),
      (∀ ip, 0 ≤ g0 ip) ∧ N.StrictlyImplementable τ (N.single g0) B ∧
        ¬ N.Extremal (N.single g0) B := by
  let N : Inst := { I := Unit, P := fun _ => Unit, d := fun _ => 1, d_pos := fun _ => one_pos }
  have huniv : (Finset.univ : Finset N.Path) = {⟨(), ()⟩} := by
    ext ⟨a, b⟩
    change Unit at a
    change Unit at b
    cases a; cases b; simp
  have hfeas : ∀ x ∈ N.feasible, x ⟨(), ()⟩ = 1 := by
    intro x hx
    simpa using hx.2 ()
  have htot : ∀ x ∈ N.feasible, Inst.totalExt (N.single (fun _ => (1 : ℝ))) () x = 1 := by
    intro x hx
    simp only [Inst.totalExt, Inst.single, one_mul]
    rw [huniv, Finset.sum_singleton, hfeas x hx]
  have x0feas : (fun _ => (1 : ℝ)) ∈ N.feasible := by
    refine ⟨fun _ => zero_le_one, fun i => ?_⟩
    simp [N]
  have hBF : ∀ c : ℝ, 1 ≤ c → N.BudgetFeasible (N.single (fun _ => (1 : ℝ))) (fun _ => c) := by
    intro c hc
    exact ⟨fun _ => by linarith, _, x0feas, fun j => by rw [htot _ x0feas]; exact hc⟩
  refine ⟨N, fun _ _ => 0, fun _ => 1, fun _ => 2, fun _ => zero_le_one, ?_, ?_⟩
  · refine ⟨fun _ => by norm_num, fun _ => 0, fun _ => le_rfl, ⟨fun _ => 1, ?_, ?_⟩, ?_⟩
    · refine ⟨x0feas, fun i p q _ => ?_⟩
      have : p = q := Subsingleton.elim _ _
      subst this; exact le_rfl
    · intro j; rw [htot _ x0feas]; norm_num
    · intro x hx j; rw [htot _ hx.1]; norm_num
  · intro hext
    refine hext.2 (fun _ => 1) (fun _ => 3) (1 / 2) (hBF 1 le_rfl) (hBF 3 (by norm_num)) ?_
      (by norm_num) (by norm_num) ?_
    · intro h
      have := congrFun h ()
      norm_num at this
    · funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      norm_num
