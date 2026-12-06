-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_18_2_17
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T07:11:09.808314+00:00
-- url     : https://prove2.me/submissions/36af2afd-cf15-4516-8328-a423cd0f577e

import Definitions.hex_bd.hex_d3.Def_RamanujanLostNotebook_PartI_ch18_ch18Legendre
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_6d.hex_14.Def_RNotes_PartI_Chapter18_Entry_18_2_17
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_18_2_17`

Title: Companion phi quotient.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Entry 18.2.17, p. 405, eq. (1.22); (3.52).
Follows from: theorem `RNotes.PartI.Chapter18.Entry_18_2_17.entry_18_2_17` (module `RNotes.PartI.Chapter18.Entry_18_2_17`), which proves statement `RNotes.PartI.Chapter18.entry17` of `RNotes.PartI.Chapter18.Statements` for every complex q.
Difference: extra conjuncts. The node also asserts Summable s1 and that every denominator is nonzero; rnote's statement asserts only the identity, written with tsum. rnote has only private summability helpers in the module, so these conjuncts must be proved separately (denominators: ‖q ^ k‖ < 1 for k ≥ 1).
Difference: extra conjunct thetaPhi q ≠ 0. rnote's identity uses division without this (Lean's x / 0 = 0); the nonvanishing (product form of the theta function) appears in the rnote module only through private helpers, so it must be proved separately.
Difference: none in the domain (rnote's printedDomain q is ‖q‖ < 1).
Difference: definitions. thetaPhi q = ∑' n : ℤ, q ^ (n.natAbs ^ 2) uses a natural exponent; rnote's phi q = ∑' n : ℤ, q ^ (n ^ 2) is a zpow with integer exponent; termwise equal since n ^ 2 = ((n.natAbs ^ 2 : ℕ) : ℤ).
Difference: definitions. ch18Legendre 3 n (residue test by squares mod 3) vs rnote's chi3 n (explicit residue table); they agree for every n by a finite check on n % 3 (unchecked in Lean).
-/
namespace RamanujanLostNotebook.PartI
private theorem entry18_2_17_legendre (n : ℕ) :
    ch18Legendre 3 n = RNotes.PartI.Chapter18.chi3 n := by
  have hr : n % 3 < 3 := Nat.mod_lt _ (by decide)
  unfold ch18Legendre RNotes.PartI.Chapter18.chi3
  by_cases h0 : n % 3 = 0
  · rw [if_pos h0, h0]
    norm_num
  · by_cases h1 : n % 3 = 1
    · have hs : ∃ k ∈ Finset.range 3, k ^ 2 % 3 = n % 3 :=
        ⟨1, by decide, by norm_num [h1]⟩
      rw [if_neg h0, if_pos hs, if_pos h1]
    · have h2 : n % 3 = 2 := by omega
      have hs : ¬ (∃ k ∈ Finset.range 3, k ^ 2 % 3 = n % 3) := by
        rintro ⟨k, hk, he⟩
        have hk' : k < 3 := Finset.mem_range.mp hk
        interval_cases k <;> norm_num [h2] at he
      rw [if_neg h0, if_neg hs, if_neg h1, if_pos h2]

private theorem entry18_2_17_phi (q : ℂ) :
    thetaPhi q = RNotes.PartI.Chapter18.phi q := by
  unfold thetaPhi RNotes.PartI.Chapter18.phi
  apply tsum_congr
  intro n
  have he : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by
    rw [← Int.natAbs_pow, Int.natAbs_of_nonneg (sq_nonneg n)]
  rw [← zpow_natCast, he]

private theorem entry18_2_17_phi_ne (q : ℂ) (hq : ‖q‖ < 1) :
    RNotes.PartI.Chapter18.phi q ≠ 0 := by
  by_cases hq0 : q = 0
  · subst q
    have hphi : RNotes.PartI.Chapter18.phi 0 = 1 := by
      unfold RNotes.PartI.Chapter18.phi
      rw [tsum_eq_single (0 : ℤ)]
      · norm_num
      · intro n hn
        simp [zero_zpow, pow_ne_zero 2 hn]
    rw [hphi]
    exact one_ne_zero
  · have htheta : RNotes.PartI.Chapter18.phi q = RNotes.ramanujanTheta q q := by
      unfold RNotes.PartI.Chapter18.phi RNotes.ramanujanTheta
      apply tsum_congr
      intro n
      rw [RNotes.thetaTerm_eq_jacobiTerm_of_sq q q q hq0 hq0 (by ring) n,
        div_self hq0, one_zpow, one_mul]
    have hqq : ‖q * q‖ < 1 := by
      rw [← pow_two, norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
    have hneg : ‖-q‖ < 1 := by simpa only [norm_neg] using hq
    rw [htheta, RNotes.ramanujanTheta_eq_thetaProduct q q hq0 hq0 hqq]
    unfold RNotes.ramanujanThetaProduct
    exact mul_ne_zero
      (mul_ne_zero
        (RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (-q) (q * q) hneg hqq)
        (RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (-q) (q * q) hneg hqq))
      (RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (q * q) (q * q) hqq hqq)

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    let s1 : ℕ → ℂ := fun n => (ch18Legendre 3 (n + 1) : ℂ) * q ^ (n + 1) / (1 - (-q) ^ (n + 1))
    Summable s1 ∧
      (∀ n : ℕ, (1 - (-q) ^ (n + 1)) ≠ 0) ∧
      thetaPhi (q) ≠ 0 ∧
      thetaPhi (q ^ 3) ^ 3 / thetaPhi (q) = 1 - 2 * ∑' n : ℕ, s1 n := by
  dsimp only
  simp only [entry18_2_17_legendre, entry18_2_17_phi]
  have hneg : ‖-q‖ < 1 := by simpa only [norm_neg] using hq
  refine ⟨?_, ?_, entry18_2_17_phi_ne q hq, ?_⟩
  · have hL : Summable (fun k : ℕ => (-q) ^ k / (1 - (-q) ^ k)) := by
      simpa using
        (summable_norm_pow_mul_geometric_div_one_sub (𝕜 := ℂ) 0 (r := -q) hneg)
    have hs : Summable (fun n : ℕ =>
        (-q) ^ (n + 1) / (1 - (-q) ^ (n + 1))) :=
      hL.comp_injective (by
        intro i j hij
        change i + 1 = j + 1 at hij
        omega)
    have hchi (n : ℕ) : ‖(RNotes.PartI.Chapter18.chi3 n : ℂ)‖ ≤ 1 := by
      unfold RNotes.PartI.Chapter18.chi3
      split_ifs <;> norm_num
    apply hs.norm.of_norm_bounded
    intro n
    have he : ‖q ^ (n + 1) / (1 - (-q) ^ (n + 1))‖ =
        ‖(-q) ^ (n + 1) / (1 - (-q) ^ (n + 1))‖ := by
      simp only [norm_div, norm_pow, norm_neg]
    rw [mul_div_assoc, norm_mul, he]
    calc
      _ ≤ 1 * ‖(-q) ^ (n + 1) / (1 - (-q) ^ (n + 1))‖ :=
        mul_le_mul_of_nonneg_right (hchi (n + 1)) (norm_nonneg _)
      _ = _ := one_mul _
  · intro n h
    have hp : ‖(-q) ^ (n + 1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg (-q)) hneg (by omega)
    have he : (-q) ^ (n + 1) = 1 := (sub_eq_zero.mp h).symm
    rw [he, norm_one] at hp
    exact (lt_irrefl 1) hp
  · exact RNotes.PartI.Chapter18.Entry_18_2_17.entry_18_2_17 q hq
