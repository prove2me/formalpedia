-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_4_2_15
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:28:10.236391+00:00
-- url     : https://prove2.me/submissions/1c04151e-721c-4cfb-a28e-70bb7c3a795f

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_85.hex_5c.Def_RamanujanLostNotebook_PartII_shared_ramanujanTheta
import Definitions.hex_6d.hex_49.Def_RamanujanLostNotebook_PartII_shared_thetaPsi
import Definitions.hex_79.hex_fe.Def_RNotes_PartII_Chapter04_Entry_4_2_15
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_4_2_15`

Title: Gollnitz-Gordon specialization.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 4, Entry 4.2.15, p. 88.
Follows from: `RNotes.PartII.Chapter04.Entry_4_2_15.identity`. rnote proves psi(q^4)/f(q,q^7) = sum (-1)^n (q;q^2)_n q^(n^2)/(q^2;q^2)_n for ‖q‖<1 (reusing Entry 1.7.11 with the equality reversed), with f(q,q^7) <> 0 (`Entry_4_2_15.theta_ne_zero`). Summand identical. Summability follows since the tsum equals a nonzero quotient (psi(q^4) <> 0, f(q,q^7) <> 0).
Difference: rnote states tsum equality; node states HasSum (needs the summability step).
Difference: rnote's psi q is the sum of q^(RNotesQseries.triangular n) (equal to n(n+1)/2), and rnote's ramanujanTheta (RNotes.ramanujanTheta, Foundation) uses the same Int.toNat exponent form as the platform.
-/
namespace RamanujanLostNotebook.PartII

end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    ramanujanTheta q (q ^ 7) ≠ 0 ∧
    HasSum (fun n : ℕ =>
      (-1 : ℂ) ^ n * qPoch q (q ^ 2) n * q ^ (n ^ 2) / qPoch (q ^ 2) (q ^ 2) n)
      (thetaPsi (q ^ 4) / ramanujanTheta q (q ^ 7)) := by
  have hqPoch_prod : ∀ (x y : ℂ) (m : ℕ),
      RNotesQseries.qPoch x y m = ∏ j ∈ Finset.range m, (1 - x * y ^ j) := by
    intro x y m
    induction m with
    | zero => simp [RNotesQseries.qPoch_zero]
    | succ m ih =>
        rw [RNotesQseries.qPoch_succ, ih, Finset.prod_range_succ]
  have htheta : ramanujanTheta q (q ^ 7) = RNotes.ramanujanTheta q (q ^ 7) := by
    rfl
  have hpsi : thetaPsi (q ^ 4) = RNotes.PartII.Chapter01.Entry_1_6_6.psi (q ^ 4) := by
    rfl
  have hne : ramanujanTheta q (q ^ 7) ≠ 0 := by
    rw [htheta]
    exact RNotes.PartII.Chapter04.Entry_4_2_15.theta_ne_zero q hq
  have hq4 : ‖q ^ 4‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq8 : ‖q ^ 8‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hpsi_ne : RNotes.PartII.Chapter01.Entry_1_6_6.psi (q ^ 4) ≠ 0 := by
    rw [RNotes.PartII.Chapter01.Entry_1_6_6.psi_eq_gaussProduct (q ^ 4) hq4]
    apply mul_ne_zero
    · rw [show (q ^ 4) ^ 2 = q ^ 8 by ring]
      exact RNotes.eulerPochhammerInfinity_ne_zero (q ^ 8) hq8
    · exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (-(q ^ 4)) (q ^ 4)
        (by simpa using hq4) hq4
  have hid := RNotes.PartII.Chapter04.Entry_4_2_15.identity q hq
  have hne' : RNotes.PartII.Chapter04.Entry_4_2_15.rightSeries q ≠ 0 := by
    rw [← hid]
    exact div_ne_zero hpsi_ne hne
  have hsum : Summable (fun n : ℕ => RNotes.PartII.Chapter04.Entry_4_2_15.rightTerm q n) := by
    by_contra h
    exact hne' (tsum_eq_zero_of_not_summable h)
  refine ⟨hne, ?_⟩
  have hhas : HasSum (fun n : ℕ => RNotes.PartII.Chapter04.Entry_4_2_15.rightTerm q n)
      (RNotes.PartII.Chapter04.Entry_4_2_15.rightSeries q) := hsum.hasSum
  convert hhas using 1
  · ext n
    simp only [RNotes.PartII.Chapter04.Entry_4_2_15.rightTerm, qPoch, RNotes.Upstream.finiteQPoch,
      hqPoch_prod]
  · rw [← hid, hpsi, htheta]
