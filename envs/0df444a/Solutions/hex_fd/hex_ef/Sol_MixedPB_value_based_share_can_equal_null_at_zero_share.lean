-- Prove2me | solution 1 for MixedPB.value_based_share_can_equal_null_at_zero_share
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:01:30.652751+00:00
-- url     : https://prove2.me/submissions/dfb8fd6a-a37a-4c01-83fa-a9886bcdf4dc

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

open MixedPB in
theorem solution :
    ∃ (I : Instance 2 (Fin 1)) (P₀ : Finset (Fin 1)) (vstar : ℝ) (b : Fin 2 → ℝ),
      P₀.Nonempty ∧ IsThresholdValue I I.cost (costSet I P₀ + 0 * I.budget) P₀ vstar ∧
      IsRebalanced I 0 (valueBasedPayment I I.cost P₀ vstar) b ∧
      IsMinimumVoterBudgetShare I (valueBasedPayment I I.cost P₀ vstar) b 0 := by
  let I : Instance 2 (Fin 1) :=
    { budget := 1
      approvals := ![{0}, ∅]
      cost := fun _ => 1
      n_pos := by norm_num
      budget_pos := by norm_num
      cost_pos := fun _ => by norm_num
      support_nonempty := fun p => ⟨0, by fin_cases p; simp⟩ }
  have hπ1 : valueBasedPayment I I.cost {0} 0 1 = 0 := by
    simp [valueBasedPayment, I]
  have hπ0 : valueBasedPayment I I.cost {0} 0 0 ≥ 0 := by
    unfold valueBasedPayment
    refine Finset.sum_nonneg fun p _ => ?_
    simp [I]
  have hE : IsMinimumEndowment (valueBasedPayment I I.cost {0} 0) (fun _ => 0) 0 := by
    refine ⟨fun i => ?_, 1, by simp [hπ1]⟩
    fin_cases i
    · simpa using hπ0
    · simp [hπ1]
  refine ⟨I, {0}, 0, fun _ => 0, ⟨0, by simp⟩, Or.inl ⟨?_, rfl⟩, ⟨⟨fun _ => le_rfl, by simp⟩, 0, hE,
    ?_⟩, 0, hE, by simp⟩
  · rintro ⟨p, hp, -⟩
    fin_cases p; simp at hp
  · rintro b' L' ⟨hb0, hsum⟩ ⟨hL, -⟩
    have hz : ∑ i, b' i = 0 := by rw [hsum]; simp
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hb0 i).1 hz 1 (Finset.mem_univ _)
    have := hL 1
    rw [hπ1, h1] at this; simpa using this
