-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_18_2_14
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T07:09:25.062854+00:00
-- url     : https://prove2.me/submissions/c445d3f2-1bb0-42c1-8318-d239fdac6f3a

import Definitions.hex_bd.hex_d3.Def_RamanujanLostNotebook_PartI_ch18_ch18Legendre
import Definitions.hex_52.hex_ed.Def_RamanujanLostNotebook_PartI_ch18_ch18Theta7
import Definitions.hex_86.hex_81.Def_RNotes_PartI_Chapter18_Entry_18_2_14
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_18_2_14`

Title: Discriminant-seven quadratic theta.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Entry 18.2.14, p. 404, eq. (18.2.14); manuscript (1.91), (3.41).
Follows from: theorem `RNotes.PartI.Chapter18.Entry_18_2_14.entry_18_2_14` (module `RNotes.PartI.Chapter18.Entry_18_2_14`), which proves statement `RNotes.PartI.Chapter18.entry14` of `RNotes.PartI.Chapter18.Statements` for every complex q.
Difference: extra conjuncts. The node also asserts Summable s1 and that every denominator is nonzero; rnote's statement asserts only the identity, written with tsum. rnote has only private summability helpers in the module, so these conjuncts must be proved separately (denominators: ‖q ^ k‖ < 1 for k ≥ 1).
Difference: none in the domain (rnote's printedDomain q is ‖q‖ < 1).
Difference: definitions. ch18Theta7 q = ∑' v : ℤ × ℤ, q ^ (m^2 + m*n + 2*n^2).toNat (natural exponent); rnote's thetaT q is the same sum with zpow of the integer form; termwise equal because the form is nonnegative (unchecked in Lean).
Difference: definitions. ch18Legendre 7 n (residue test by squares mod 7) vs rnote's chi7 n (explicit residue table); they agree for every n by a finite check on n % 7 (unchecked in Lean).
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    let s1 : ℕ → ℂ := fun n => (ch18Legendre 7 (n + 1) : ℂ) * q ^ (n + 1) / (1 - q ^ (n + 1))
    Summable s1 ∧
      (∀ n : ℕ, (1 - q ^ (n + 1)) ≠ 0) ∧
      ch18Theta7 q = 1 + 2 * ∑' n : ℕ, s1 n := by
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
  have htheta : ch18Theta7 q = RNotes.PartI.Chapter18.thetaT q := by
    unfold ch18Theta7 RNotes.PartI.Chapter18.thetaT
    apply tsum_congr
    intro p
    have hn : 0 ≤ p.1 ^ 2 + p.1 * p.2 + 2 * p.2 ^ 2 := by
      nlinarith only [sq_nonneg (2 * p.1 + p.2), sq_nonneg p.2]
    rw [← zpow_natCast, Int.toNat_of_nonneg hn]
  have hden (n : ℕ) : 1 - ‖q‖ ≤ ‖1 - q ^ (n + 1)‖ := by
    have hpow : ‖q‖ ^ (n + 1) ≤ ‖q‖ := by
      rw [pow_succ]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le)
    have h := norm_sub_norm_le (1 : ℂ) (q ^ (n + 1))
    rw [norm_one, norm_pow] at h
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
  · rw [htheta]
    simp only [hleg]
    exact RNotes.PartI.Chapter18.Entry_18_2_14.entry_18_2_14 q hq
