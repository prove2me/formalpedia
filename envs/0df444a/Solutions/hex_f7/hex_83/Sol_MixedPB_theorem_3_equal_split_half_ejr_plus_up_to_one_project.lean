-- Prove2me | solution 1 for MixedPB.theorem_3_equal_split_half_ejr_plus_up_to_one_project
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:13:39.643312+00:00
-- url     : https://prove2.me/submissions/42139a03-91cb-4580-98ec-09d3c0049554

import Theorems.hex_aa.hex_16.Thm_MixedPB_theorem_3_one_project_exact_group_factor
import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar) :
    EJRPlusK I (αE * (1 / 2)) 1 Pstar := by
  have hαE : 0 ≤ αE := by
    obtain ⟨L, ⟨hL1, ⟨j0, hj0⟩⟩, hα⟩ := hmin
    have hb0 : ∀ i, 0 ≤ b i := hprofile.2.2.1.1
    have hπ0 : ∀ i, 0 ≤ π i := hprofile.2.1.1
    have hL0 : 0 ≤ L := by rw [← hj0]; linarith [hb0 j0, hπ0 j0]
    rw [hα]; exact div_nonneg (mul_nonneg hL0 (Nat.cast_nonneg _)) I.budget_pos.le
  intro N' hne Q hQ hQc
  obtain ⟨q, rfl⟩ := Finset.card_eq_one.1 hQc
  have hq : q ∈ commonApproved I N' \ Pstar := hQ (Finset.mem_singleton_self q)
  obtain ⟨i, hi, hlt⟩ := theorem_3_one_project_exact_group_factor I v B_G hBG pre Pstar α αE π b
    hgreedy hequal hprofile hmin hmes N' hne q hq
  refine ⟨i, hi, lt_of_le_of_lt ?_ (by simpa [costSet] using hlt)⟩
  have hg : (0 : ℝ) < N'.card := by exact_mod_cast Finset.card_pos.2 hne
  have hnpos : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hB := I.budget_pos
  have hfac : 1 / 2 ≤ ((N'.card : ℝ) + 1) / (2 * (N'.card : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have h1 : αE * (1 / 2) ≤ αE * (((N'.card : ℝ) + 1) / (2 * (N'.card : ℝ))) :=
    mul_le_mul_of_nonneg_left hfac hαE
  have h2 : 0 ≤ (N'.card : ℝ) * I.budget / (n : ℝ) := by positivity
  have := mul_le_mul_of_nonneg_right h1 h2
  calc αE * (1 / 2) * (N'.card : ℝ) * I.budget / (n : ℝ)
      = αE * (1 / 2) * ((N'.card : ℝ) * I.budget / (n : ℝ)) := by ring
    _ ≤ αE * (((N'.card : ℝ) + 1) / (2 * (N'.card : ℝ))) * ((N'.card : ℝ) * I.budget / (n : ℝ)) :=
        this
    _ = _ := by ring
