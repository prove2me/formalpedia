-- Prove2me | solution 1 for NullConeCap.regulator_norm_diverges
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T09:20:44.634131+00:00
-- url     : https://prove2.me/submissions/269289e6-c189-4f71-821e-a0e996edb0cb

import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Tactic.Linarith
open Filter
open scoped Topology



variable {ι κ E : Type*} [NormedAddCommGroup E]

theorem checked_regulator_norm_diverges [Infinite ι] {F : Filter κ}
    (column : κ → ι → E) (exactColumn : ι → E) (normSq : κ → ℝ) {m : ℝ}
    (hm : 0 < m) (floor : ∀ i, m ≤ ‖exactColumn i‖ ^ 2)
    (fixed : ∀ i, Tendsto (fun a => column a i) F (𝓝 (exactColumn i)))
    (dominates : ∀ a (P : Finset ι), ∑ i ∈ P, ‖column a i‖ ^ 2 ≤ normSq a) :
    Tendsto normSq F atTop := by
  classical
  apply tendsto_atTop.2
  intro B
  obtain ⟨n, hn⟩ := exists_nat_gt (B / m)
  obtain ⟨P, card⟩ := Infinite.exists_subset_card_eq ι n
  have large : B < ∑ i ∈ P, ‖exactColumn i‖ ^ 2 := calc
    B < (n : ℝ) * m := (div_lt_iff₀ hm).mp hn
    _ = ∑ _i ∈ P, m := by simp [card]
    _ ≤ _ := Finset.sum_le_sum fun i _ => floor i
  have h := tendsto_finsetSum P (fun i _ => (fixed i).norm.pow 2)
  filter_upwards [h.eventually (lt_mem_nhds large)] with a ha
  exact ha.le.trans (dominates a P)


theorem solution {ι κ E : Type*} [NormedAddCommGroup E]  [Infinite ι] {F : Filter κ}
    (column : κ → ι → E) (exactColumn : ι → E) (normSq : κ → ℝ) {m : ℝ}
    (hm : 0 < m) (floor : ∀ i, m ≤ ‖exactColumn i‖ ^ 2)
    (fixed : ∀ i, Tendsto (fun a => column a i) F (𝓝 (exactColumn i)))
    (dominates : ∀ a (P : Finset ι), ∑ i ∈ P, ‖column a i‖ ^ 2 ≤ normSq a) :
    Tendsto normSq F atTop := by
  exact checked_regulator_norm_diverges column exactColumn normSq hm floor fixed dominates
