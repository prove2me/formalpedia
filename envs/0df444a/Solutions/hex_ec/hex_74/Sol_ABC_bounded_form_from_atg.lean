-- Prove2me | solution 1 for ABC.bounded_form_from_atg
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-19T10:07:39.695569+00:00
-- url     : https://prove2.me/submissions/8ef8ad03-3358-4d57-9e3a-757e78082ccf

import Theorems.hex_2c.hex_7c.Thm_OAI_NumberTheory_ABC_abc_variants_lt_constant_mul
import Definitions.hex_ea.hex_79.Def_radicalDM

/-! Candidate proof of `ABC.explicit_bound` (Prove2.me theorem id 0300ef37).

Donor: ATG card `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul` (Proved).
Bridge: `radical n = radicalDM n` by definitional unfolding, `0 < c` from `a + b = c`,
`0 < K` from `max K 1`, and `<` weakened to `≤`.
-/

theorem solution (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧
      ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c →
        ({a, b, c} : Set ℕ).Pairwise Nat.Coprime →
        (c : ℝ) ≤ K * (radicalDM (a * b * c) : ℝ) ^ (1 + ε) := by
  obtain ⟨K, hK⟩ := OAI.NumberTheory.ABC.abc.variants.lt_constant_mul ε hε
  refine ⟨max K 1, lt_of_lt_of_le zero_lt_one (le_max_right K 1), ?_⟩
  intro a b c ha hb hab hcop
  have hc : 0 < c := by omega
  have h1 : (c : ℝ) < K * (OAI.NumberTheory.ABC.radical (a * b * c) : ℝ) ^ (1 + ε) :=
    hK a b c ha hb hc hcop hab
  have hrad : OAI.NumberTheory.ABC.radical (a * b * c) = radicalDM (a * b * c) := by
    first
    | rfl
    | unfold OAI.NumberTheory.ABC.radical radicalDM
      exact Finset.prod_congr rfl (fun p _ => rfl)
  rw [hrad] at h1
  have hrpow : 0 ≤ (radicalDM (a * b * c) : ℝ) ^ (1 + ε) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  calc (c : ℝ) ≤ K * (radicalDM (a * b * c) : ℝ) ^ (1 + ε) := le_of_lt h1
    _ ≤ max K 1 * (radicalDM (a * b * c) : ℝ) ^ (1 + ε) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hrpow
