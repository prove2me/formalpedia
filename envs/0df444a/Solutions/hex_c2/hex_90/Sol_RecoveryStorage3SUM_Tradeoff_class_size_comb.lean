-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.class_size_comb
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:27:17.093159+00:00
-- url     : https://prove2.me/submissions/8e6fa5ab-804b-40cf-9013-b5c477a1b90d

import Theorems.hex_a8.hex_db.Thm_RecoveryStorage3SUM_Tradeoff_target_part

set_option autoImplicit false

theorem solution (A B Cstar : Finset ℤ) (M : Finset (ℤ × ℤ)) (c : ℤ) (T : ℕ)
    (hM : ∀ x ∈ M, x.1 ∈ A ∧ x.2 ∈ B ∧ x.1 + x.2 ∉ Cstar)
    (hlight : c ∉ Cstar → (A.filter (fun a => c - a ∈ B)).card ≤ T)
    (hY : (M.filter (fun x => ¬ x.1 + x.2 = c)).card ≤ T) :
    M.card ≤ 2 * T := by
  have h1 := RecoveryStorage3SUM.Tradeoff.target_part A B Cstar M c hM
  have h2 : (M.filter (fun x => x.1 + x.2 = c)).card ≤ T := by
    split_ifs at h1 with hc
    · omega
    · exact le_trans h1 (hlight hc)
  have hs := Finset.card_filter_add_card_filter_not (s := M) (fun x : ℤ × ℤ => x.1 + x.2 = c)
  omega
