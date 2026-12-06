-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_18_2_12
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T07:09:22.948856+00:00
-- url     : https://prove2.me/submissions/5cb371c4-83cf-4153-b4df-6d81e9ec86fb

import Definitions.hex_bd.hex_d3.Def_RamanujanLostNotebook_PartI_ch18_ch18Legendre
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_30.hex_54.Def_RNotes_PartI_Chapter18_Entry_18_2_12
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_18_2_12`

Title: Discriminant-seven product of phi.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Entry 18.2.12, p. 403, eq. (1.71).
Follows from: theorem `RNotes.PartI.Chapter18.Entry_18_2_12.entry_18_2_12` (module `RNotes.PartI.Chapter18.Entry_18_2_12`), which proves statement `RNotes.PartI.Chapter18.entry12` of `RNotes.PartI.Chapter18.Statements` for every complex q.
Difference: extra conjuncts. The node also asserts Summable s1 and that every denominator is nonzero; rnote's statement asserts only the identity, written with tsum. rnote has only private summability helpers in the module, so these conjuncts must be proved separately (denominators: ‖q ^ k‖ < 1 for k ≥ 1).
Difference: none in the domain (rnote's printedDomain q is ‖q‖ < 1).
Difference: definitions. thetaPhi q = ∑' n : ℤ, q ^ (n.natAbs ^ 2) uses a natural exponent; rnote's phi q = ∑' n : ℤ, q ^ (n ^ 2) is a zpow with integer exponent; termwise equal since n ^ 2 = ((n.natAbs ^ 2 : ℕ) : ℤ).
Difference: definitions. ch18Legendre 7 n (residue test by squares mod 7) vs rnote's chi7 n (explicit residue table); they agree for every n by a finite check on n % 7 (unchecked in Lean).
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    let s1 : ℕ → ℂ := fun n => (ch18Legendre 7 (n + 1) : ℂ) * q ^ (n + 1) / (1 - (-q) ^ (n + 1))
    Summable s1 ∧
      (∀ n : ℕ, (1 - (-q) ^ (n + 1)) ≠ 0) ∧
      thetaPhi (q) * thetaPhi (q ^ 7) = 1 + 2 * ∑' n : ℕ, s1 n := by
  classical
  dsimp only
  have hsq (r : ℕ) :
      (∃ k ∈ Finset.range 7, k ^ 2 % 7 = r) ↔
        r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 4 := by
    constructor
    · rintro ⟨k, hk, he⟩
      have hk' : k < 7 := Finset.mem_range.mp hk
      interval_cases k <;> norm_num at he ⊢ <;> omega
    · intro h
      rcases h with h | h | h | h
      · subst r
        exact ⟨0, by decide, by decide⟩
      · subst r
        exact ⟨1, by decide, by decide⟩
      · subst r
        exact ⟨3, by decide, by decide⟩
      · subst r
        exact ⟨2, by decide, by decide⟩
  have hleg (n : ℕ) : ch18Legendre 7 n = RNotes.PartI.Chapter18.chi7 n := by
    have hlt : n % 7 < 7 := Nat.mod_lt _ (by decide)
    have hcases : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨
        n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
    simp only [ch18Legendre, RNotes.PartI.Chapter18.chi7, hsq]
    rcases hcases with h | h | h | h | h | h | h <;> simp [h]
  have hphi (z : ℂ) : thetaPhi z = RNotes.PartI.Chapter18.phi z := by
    unfold thetaPhi RNotes.PartI.Chapter18.phi
    apply tsum_congr
    intro n
    have hn : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by
      push_cast
      exact sq_abs n
    rw [← zpow_natCast, hn]
  have hden (n : ℕ) : 1 - ‖q‖ ≤ ‖1 - (-q) ^ (n + 1)‖ := by
    have hpow : ‖q‖ ^ (n + 1) ≤ ‖q‖ := by
      rw [pow_succ]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le)
    have h := norm_sub_norm_le (1 : ℂ) ((-q) ^ (n + 1))
    simp only [norm_one, norm_pow, norm_neg] at h
    linarith
  have hpos : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  have hmajor : Summable (fun n : ℕ => ‖q‖ ^ n / (1 - ‖q‖)) := by
    simpa only [div_eq_mul_inv] using
      (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right (1 - ‖q‖)⁻¹
  refine ⟨hmajor.of_norm_bounded ?_, ?_, ?_⟩
  · intro n
    have hchar : ‖(ch18Legendre 7 (n + 1) : ℂ)‖ ≤ 1 := by
      rw [hleg]
      unfold RNotes.PartI.Chapter18.chi7
      split_ifs <;> norm_num
    have hnum : ‖(ch18Legendre 7 (n + 1) : ℂ)‖ * ‖q‖ ^ (n + 1) ≤ ‖q‖ ^ n := by
      calc
        _ ≤ ‖q‖ ^ (n + 1) := mul_le_of_le_one_left (by positivity) hchar
        _ ≤ _ := pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
    rw [norm_div, norm_mul, norm_pow]
    calc
      _ ≤ (‖(ch18Legendre 7 (n + 1) : ℂ)‖ * ‖q‖ ^ (n + 1)) / (1 - ‖q‖) :=
        div_le_div_of_nonneg_left (by positivity) hpos (hden n)
      _ ≤ _ := div_le_div_of_nonneg_right hnum hpos.le
  · intro n
    exact norm_pos_iff.mp (hpos.trans_le (hden n))
  · rw [hphi q, hphi (q ^ 7)]
    simp only [hleg]
    exact RNotes.PartI.Chapter18.Entry_18_2_12.entry_18_2_12 q hq
