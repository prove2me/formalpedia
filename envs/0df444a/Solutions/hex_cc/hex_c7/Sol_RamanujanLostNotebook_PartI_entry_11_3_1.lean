-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_11_3_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:57:08.088986+00:00
-- url     : https://prove2.me/submissions/9b35dd5a-d65e-4620-8d95-b72479fff1ba

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_6c.hex_8e.Def_RNotes_PartI_Chapter11_Entry_11_3_1
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_11_3_1`

Title: Rogers–Ramanujan–Slater series identity (11.3.4).
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 11, Entry 11.3.1, p. 254, eq. (11.3.4).
Follows from: `RNotes.PartI.Chapter11.Entry_11_3_1.entry_11_3_1`, which proves the statement def `RNotes.PartI.Chapter11.Entry_11_3.entry01` of `RNotes/PartI/Chapter11/Statements.lean`, display (11.3.4).
Difference: the rnote theorem gives a `tsum` equation under `printedDomain q` (that is `‖q‖ < 1`); the node asks for `HasSum`, so summability of the left-hand series must be proved separately.
Difference: the node adds the conjuncts `qPoch q q (2 * n) ≠ 0` and `qPochInf q q ≠ 0`.
Difference: the right side differs in form: rnote has `G6 (q ^ 2) / qPochhammerInfinity q q` with the product `G6 x = (x^3; x^6)_∞^2 (x^6; x^6)_∞`; the node has the theta series `thetaPhi (-(q ^ 6)) / qPochInf q q`. They agree by the product formula `φ(-x) = (x; x^2)_∞^2 (x^2; x^2)_∞` at `x = q^6`, from the Jacobi triple product (`RNotes.Upstream.jacobiTripleProduct`; its fit here is unchecked).
Difference: rnote `poch`, `qPochhammerInfinity` (product of `qPochhammerFactor a q n = 1 - a * q ^ n`) and `G`/`H` are the platform `qPoch`, `qPochInf` and `rrG`/`rrH` with the same formulas; they differ only in name.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    (∀ n : ℕ, qPoch q q (2 * n) ≠ 0) ∧
    qPochInf q q ≠ 0 ∧
    HasSum (fun n : ℕ => qPoch (-q) (q ^ 2) n * q ^ (n ^ 2) / qPoch q q (2 * n))
      (thetaPhi (-(q ^ 6)) / qPochInf q q) := by
  have hq2 := RNotes.PartI.Chapter11.Entry_11_3_1.norm_pow_lt_one_of_disk
    q hq 2 (by norm_num)
  have hden : RNotes.PartII.Chapter03.Entry_3_4_1.DenominatorAdmissible 1 q := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro n
      simpa only [one_mul] using
        RNotes.finiteQPoch_ne_zero_of_norm_lt_one q q hq hq (2 * n)
    · intro n
      simpa only [div_one] using
        RNotes.finiteQPoch_ne_zero_of_norm_lt_one (-q) (q ^ 2)
          (by simpa only [norm_neg] using hq) hq2 n
    · simpa only [one_mul] using RNotes.eulerPochhammerInfinity_ne_zero q hq
    · simpa only [div_one] using
        RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (-q) (q ^ 2)
          (by simpa only [norm_neg] using hq) hq2
    · by_cases hz : q = 0
      · subst q
        norm_num [RNotes.ramanujanTheta_right_zero]
      · simpa only [div_one] using
          RNotes.PartI.Chapter11.Entry_11_3_1.theta_one_ne_zero q hq hz
  have hsource : RNotes.PartII.Chapter03.Entry_3_4_1.sourceDomain 1 q :=
    ⟨hq, by norm_num⟩
  have hfirst :=
    RNotes.PartII.Chapter03.Entry_3_4_1.firstTerm_summable hsource hden
  have hterm (n : ℕ) :
      qPoch (-q) (q ^ 2) n * q ^ (n ^ 2) / qPoch q q (2 * n) =
        RNotes.PartII.Chapter03.Entry_3_4_1.firstTerm 1 q n := by
    change RNotes.PartI.Chapter11.poch (-q) (q ^ 2) n * q ^ (n ^ 2) /
      RNotes.PartI.Chapter11.poch q q (2 * n) = _
    simp only [RNotes.PartI.Chapter11.Entry_11_3_1.poch_eq_finiteQPoch,
      RNotes.PartII.Chapter03.Entry_3_4_1.firstTerm, neg_one_mul,
      one_mul, one_pow, mul_one]
    ring
  have hs : Summable (fun n : ℕ =>
      qPoch (-q) (q ^ 2) n * q ^ (n ^ 2) / qPoch q q (2 * n)) :=
    hfirst.congr (fun n => (hterm n).symm)
  have htheta : thetaPhi (-(q ^ 6)) = RNotes.PartI.Chapter11.G6 (q ^ 2) := by
    by_cases hz : q = 0
    · subst q
      have hzero : thetaPhi (0 : ℂ) = 1 := by
        unfold thetaPhi
        rw [tsum_eq_single (0 : ℤ)]
        · simp
        · intro n hn
          have hn' : n.natAbs ≠ 0 := by simpa using hn
          exact zero_pow (pow_ne_zero 2 hn')
      simpa [RNotes.PartI.Chapter11.G6, RNotes.qPochhammerInfinity,
        RNotes.qPochhammerFactor] using hzero
    · let x : ℂ := -(q ^ 6)
      have hx : x ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 6 hz)
      have hxx : x * x = q ^ 12 := by
        dsimp [x]
        ring
      have h12 := RNotes.PartI.Chapter11.Entry_11_3_1.norm_pow_lt_one_of_disk
        q hq 12 (by norm_num)
      have hprod : ‖x * x‖ < 1 := by
        rw [hxx]
        exact h12
      have hphi : thetaPhi x = RNotes.ramanujanTheta x x := by
        unfold thetaPhi RNotes.ramanujanTheta
        apply tsum_congr
        intro n
        rw [RNotes.thetaTerm_eq_jacobiTerm_of_sq x x x hx hx (by ring) n,
          div_self hx, one_zpow, one_mul]
        have he : n ^ 2 = ((n.natAbs ^ 2 : ℕ) : ℤ) := by
          rw [Nat.cast_pow, Int.natAbs_sq]
        rw [he, zpow_natCast]
      change thetaPhi x = RNotes.PartI.Chapter11.G6 (q ^ 2)
      rw [hphi, RNotes.ramanujanTheta_eq_thetaProduct x x hx hx hprod]
      unfold RNotes.ramanujanThetaProduct RNotes.PartI.Chapter11.G6
      rw [hxx, show -x = q ^ 6 by simp [x],
        show (q ^ 2) ^ 3 = q ^ 6 by ring,
        show (q ^ 2) ^ 6 = q ^ 12 by ring] <;> ring
  have he : (∑' n : ℕ,
      qPoch (-q) (q ^ 2) n * q ^ (n ^ 2) / qPoch q q (2 * n)) =
        RNotes.PartI.Chapter11.G6 (q ^ 2) / qPochInf q q := by
    have h := RNotes.PartI.Chapter11.Entry_11_3_1.entry_11_3_1 q
    unfold RNotes.PartI.Chapter11.Entry_11_3.entry01 at h
    exact h hq
  refine ⟨?_, ?_, ?_⟩
  · intro n
    change RNotes.PartI.Chapter11.poch q q (2 * n) ≠ 0
    rw [RNotes.PartI.Chapter11.Entry_11_3_1.poch_eq_finiteQPoch]
    exact RNotes.finiteQPoch_ne_zero_of_norm_lt_one q q hq hq (2 * n)
  · change RNotes.qPochhammerInfinity q q ≠ 0
    exact RNotes.eulerPochhammerInfinity_ne_zero q hq
  · rw [htheta, ← he]
    exact hs.hasSum
