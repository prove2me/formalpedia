-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_11_2_2_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T20:23:15.245211+00:00
-- url     : https://prove2.me/submissions/9c7ac70f-338e-4f50-b24d-5c7f4ddfd070

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH
import Definitions.hex_05.hex_ca.Def_RNotes_PartI_Chapter11_Entry_11_2_2
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_11_2_2_b`

Title: Rogers–Ramanujan–Slater series identity (11.2.6).
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 11, Entry 11.2.2, p. 252, eq. (11.2.6).
Follows from: `RNotes.PartI.Chapter11.Entry_11_2_2.entry_11_2_2_part02` (module `RNotes.PartI.Chapter11.Entry_11_2_2`), which proves the statement def `RNotes.PartI.Chapter11.Entry_11_2_2.part02` of `RNotes/PartI/Chapter11/Statements.lean`, display (11.2.6); this node is part 02 of the three parts of Entry 11.2.2. The same namespace has the public lemmas `poch4_ne`, `poch2_ne`, `summable_B`, `summable_C` (whether they cover these series is unchecked).
Difference: the rnote theorem gives a `tsum` equation under `printedDomain q` (that is `‖q‖ < 1`); the node asks for `HasSum`, so summability of the left-hand series must be proved separately.
Difference: the node adds the conjuncts `qPoch (q ^ 4) (q ^ 4) n * qPoch (-q) (q ^ 2) n ≠ 0` and `qPochInf (-q) q ≠ 0`, absent from the rnote statement.
Difference: rnote `poch`, `qPochhammerInfinity` (product of `qPochhammerFactor a q n = 1 - a * q ^ n`) and `G`/`H` are the platform `qPoch`, `qPochInf` and `rrG`/`rrH` with the same formulas; they differ only in name.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    (∀ n : ℕ, qPoch (q ^ 4) (q ^ 4) n * qPoch (-q) (q ^ 2) n ≠ 0) ∧
    qPochInf (-q) q ≠ 0 ∧
    HasSum (fun n : ℕ => (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 - 2 * n) / (qPoch (q ^ 4) (q ^ 4) n * qPoch (-q) (q ^ 2) n))
      (rrH q / qPochInf (-q) q) := by
  have hpoch (a r : ℂ) (n : ℕ) :
      qPoch a r n = RNotes.PartI.Chapter11.poch a r n := by
    rfl
  have hinf (a r : ℂ) :
      qPochInf a r = RNotes.qPochhammerInfinity a r := by
    rfl
  have hH (r : ℂ) : rrH r = RNotes.PartI.Chapter11.H r := by
    simp only [rrH, RNotes.PartI.Chapter11.H, hpoch]
  refine ⟨?_, ?_, ?_⟩
  · intro n
    simp only [hpoch]
    exact mul_ne_zero
      (RNotes.PartI.Chapter11.Entry_11_2_2.poch4_ne hq n)
      (RNotes.PartI.Chapter11.Entry_11_2_2.poch2_ne hq n)
  · rw [hinf]
    exact RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch (-q) q hq
      (RNotes.finiteQPoch_ne_zero_of_norm_lt_one (-q) q
        (by simpa only [norm_neg] using hq) hq)
  · have he :
        (∑' n : ℕ, RNotes.PartI.Chapter11.Entry_11_2_2.B q n) =
          RNotes.PartI.Chapter11.H q /
            RNotes.qPochhammerInfinity (-q) q :=
      RNotes.PartI.Chapter11.Entry_11_2_2.entry_11_2_2_part02 q hq
    have hs : HasSum (RNotes.PartI.Chapter11.Entry_11_2_2.B q)
        (RNotes.PartI.Chapter11.H q /
          RNotes.qPochhammerInfinity (-q) q) := by
      rw [← he]
      exact (RNotes.PartI.Chapter11.Entry_11_2_2.summable_B q hq).hasSum
    simp only [hpoch, hinf, hH]
    exact hs
