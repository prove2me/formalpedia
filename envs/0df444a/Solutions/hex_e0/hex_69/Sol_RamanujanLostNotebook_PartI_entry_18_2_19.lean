-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_18_2_19
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T20:26:06.133324+00:00
-- url     : https://prove2.me/submissions/cf0ac6bb-7a9b-4cf2-bc6b-7400a465d5e5

import Definitions.hex_bd.hex_d3.Def_RamanujanLostNotebook_PartI_ch18_ch18Legendre
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
import Definitions.hex_c5.hex_b2.Def_RNotes_PartI_Chapter18_Entry_18_2_19
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_18_2_19`

Title: Companion psi quotient.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Entry 18.2.19, p. 406, eq. (1.32); (3.62).
Follows from: theorem `RNotes.PartI.Chapter18.Entry_18_2_19.entry_18_2_19` (module `RNotes.PartI.Chapter18.Entry_18_2_19`), which proves statement `RNotes.PartI.Chapter18.entry19` of `RNotes.PartI.Chapter18.Statements` for every complex q.
Difference: extra conjuncts. The node also asserts Summable s1 and that every denominator is nonzero; rnote's statement asserts only the identity, written with tsum. rnote has only private summability helpers in the module, so these conjuncts must be proved separately (denominators: ‖q ^ k‖ < 1 for k ≥ 1).
Difference: extra conjunct thetaPsi q ≠ 0. rnote's identity uses division without this (Lean's x / 0 = 0); the nonvanishing (product form of the theta function) appears in the rnote module only through private helpers, so it must be proved separately.
Difference: none in the domain (rnote's printedDomain q is ‖q‖ < 1).
Difference: none for psi (thetaPsi and rnote's psi have the same defining series).
Difference: definitions. ch18Legendre 3 n (residue test by squares mod 3) vs rnote's chi3 n (explicit residue table); they agree for every n by a finite check on n % 3 (unchecked in Lean).
-/
namespace RamanujanLostNotebook.PartI

private theorem entry18_2_19_legendre (n : ℕ) :
    ch18Legendre 3 n = RNotes.PartI.Chapter18.chi3 n := by
  classical
  have hsq (r : ℕ) :
      (∃ k ∈ Finset.range 3, k ^ 2 % 3 = r) ↔ r = 0 ∨ r = 1 := by
    constructor
    · rintro ⟨k, hk, he⟩
      have hk' : k < 3 := Finset.mem_range.mp hk
      interval_cases k <;> norm_num at he ⊢ <;> omega
    · rintro (rfl | rfl)
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
  have hlt : n % 3 < 3 := Nat.mod_lt _ (by decide)
  have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  simp only [ch18Legendre, RNotes.PartI.Chapter18.chi3, hsq]
  rcases hcases with h | h | h <;> simp [h]

private theorem entry18_2_19_psi (q : ℂ) :
    thetaPsi q = RNotes.PartI.Chapter18.psi q := rfl

private theorem entry18_2_19_psi_ne (q : ℂ) (hq : ‖q‖ < 1) :
    RNotes.PartI.Chapter18.psi q ≠ 0 := by
  change RNotes.PartII.Chapter01.Entry_1_6_6.psi q ≠ 0
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hneg : ‖-q‖ < 1 := by simpa only [norm_neg] using hq
  rw [RNotes.PartII.Chapter01.Entry_1_6_6.psi_eq_gaussProduct q hq]
  exact mul_ne_zero
    (RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hq2 hq2)
    (RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hneg hq)

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    let s1 : ℕ → ℂ := fun n => (ch18Legendre 3 (n + 1) : ℂ) * q ^ (n + 1) / (1 - q ^ (2 * (n + 1)))
    Summable s1 ∧
      (∀ n : ℕ, (1 - q ^ (2 * (n + 1))) ≠ 0) ∧
      thetaPsi (q) ≠ 0 ∧
      q * thetaPsi (q ^ 3) ^ 3 / thetaPsi (q) = ∑' n : ℕ, s1 n := by
  dsimp only
  simp only [entry18_2_19_legendre, entry18_2_19_psi]
  have hpos : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  have hden (n : ℕ) : 1 - ‖q‖ ≤ ‖1 - q ^ (2 * (n + 1))‖ := by
    have hpow : ‖q‖ ^ (2 * (n + 1)) ≤ ‖q‖ := by
      calc
        _ ≤ ‖q‖ ^ (1 : ℕ) :=
          pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
        _ = _ := pow_one _
    have h := norm_sub_norm_le (1 : ℂ) (q ^ (2 * (n + 1)))
    rw [norm_one, norm_pow] at h
    linarith
  have hmajor : Summable (fun n : ℕ => ‖q‖ ^ n / (1 - ‖q‖)) := by
    simpa only [div_eq_mul_inv] using
      (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right (1 - ‖q‖)⁻¹
  refine ⟨hmajor.of_norm_bounded ?_, ?_, entry18_2_19_psi_ne q hq, ?_⟩
  · intro n
    have hchar : ‖(RNotes.PartI.Chapter18.chi3 (n + 1) : ℂ)‖ ≤ 1 := by
      unfold RNotes.PartI.Chapter18.chi3
      split_ifs <;> norm_num
    have hnum :
        ‖(RNotes.PartI.Chapter18.chi3 (n + 1) : ℂ)‖ * ‖q‖ ^ (n + 1) ≤
          ‖q‖ ^ n := by
      calc
        _ ≤ ‖q‖ ^ (n + 1) :=
          mul_le_of_le_one_left (by positivity) hchar
        _ ≤ _ := pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
    rw [norm_div, norm_mul, norm_pow]
    calc
      _ ≤ (‖(RNotes.PartI.Chapter18.chi3 (n + 1) : ℂ)‖ * ‖q‖ ^ (n + 1)) /
          (1 - ‖q‖) :=
        div_le_div_of_nonneg_left (by positivity) hpos (hden n)
      _ ≤ _ := div_le_div_of_nonneg_right hnum hpos.le
  · intro n
    exact norm_pos_iff.mp (hpos.trans_le (hden n))
  · exact RNotes.PartI.Chapter18.Entry_18_2_19.entry_18_2_19 q hq
