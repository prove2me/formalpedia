-- Prove2me | solution 1 for MixedPB.rebalanced_profile_exists_water_filling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:49:25.790085+00:00
-- url     : https://prove2.me/submissions/8c3888d5-a6b3-45c7-8f8c-e28c90187826

import Theorems.hex_21.hex_84.Thm_MixedPB_rebalancing_water_filling_is_optimal
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (hα : 0 ≤ α) (π : Fin n → ℝ) :
    ∃ L : ℝ, ∃ b : Fin n → ℝ, (∀ i, b i = max 0 (L - π i)) ∧
      IsRebalanced I α π b ∧ IsMinimumEndowment π b L := by
  set T := α * I.budget with hTdef
  have hT : 0 ≤ T := mul_nonneg hα I.budget_pos.le
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, I.n_pos⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ π hne
  set f : ℝ → ℝ := fun L => ∑ i, max 0 (L - π i) with hf
  have hcont : Continuous f := by
    apply continuous_finsetSum; intro i _
    exact continuous_const.max (continuous_id.sub continuous_const)
  have hf0 : f (π j) = 0 := by
    apply Finset.sum_eq_zero; intro i _
    exact max_eq_left (by have := hj i (Finset.mem_univ i); linarith)
  have hf1 : T ≤ f (π j + T) := by
    have : max 0 (π j + T - π j) ≤ f (π j + T) :=
      Finset.single_le_sum (f := fun i => max 0 (π j + T - π i))
        (fun i _ => le_max_left _ _) (Finset.mem_univ j)
    have h2 : max 0 (π j + T - π j) = T := by rw [add_sub_cancel_left]; exact max_eq_right hT
    linarith
  have hmem : T ∈ Set.Icc (f (π j)) (f (π j + T)) := ⟨by rw [hf0]; exact hT, hf1⟩
  obtain ⟨L, hLI, hL⟩ :=
    intermediate_value_Icc (by linarith) hcont.continuousOn hmem
  refine ⟨L, fun i => max 0 (L - π i), fun i => rfl, ?_⟩
  exact rebalancing_water_filling_is_optimal I α π _ L (fun i => rfl) hL ⟨j, hLI.1⟩
