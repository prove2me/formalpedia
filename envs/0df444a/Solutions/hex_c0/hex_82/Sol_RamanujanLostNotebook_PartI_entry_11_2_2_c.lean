-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_11_2_2_c
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:50:42.68278+00:00
-- url     : https://prove2.me/submissions/08ee4feb-9306-40cd-82a8-ae09d3252052

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH
import Definitions.hex_05.hex_ca.Def_RNotes_PartI_Chapter11_Entry_11_2_2
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_11_2_2_c`

Title: Rogers–Ramanujan–Slater series identity (11.2.7).
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 11, Entry 11.2.2, p. 252, eq. (11.2.7).
Follows from: `RNotes.PartI.Chapter11.Entry_11_2_2.entry_11_2_2_part03` (module `RNotes.PartI.Chapter11.Entry_11_2_2`), which proves the statement def `RNotes.PartI.Chapter11.Entry_11_2_2.part03` of `RNotes/PartI/Chapter11/Statements.lean`, display (11.2.7); this node is part 03 of the three parts of Entry 11.2.2. The same namespace has the public lemmas `poch4_ne`, `poch2_ne`, `summable_B`, `summable_C` (whether they cover these series is unchecked).
Difference: the rnote theorem gives a `tsum` equation under `printedDomain q` (that is `‖q‖ < 1`); the node asks for `HasSum`, so summability of the left-hand series must be proved separately.
Difference: the node adds the conjuncts `qPoch (q ^ 4) (q ^ 4) n * qPoch (-q) (q ^ 2) (n + 1) ≠ 0` and `qPochInf (-q) q ≠ 0`, absent from the rnote statement.
Difference: rnote `poch`, `qPochhammerInfinity` (product of `qPochhammerFactor a q n = 1 - a * q ^ n`) and `G`/`H` are the platform `qPoch`, `qPochInf` and `rrG`/`rrH` with the same formulas; they differ only in name.
-/
namespace RamanujanLostNotebook.PartI

open RNotes.PartI.Chapter11 (poch H)
open RNotes.PartI.Chapter11.Entry_11_2_2

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter11 (poch H)
open RNotes.PartI.Chapter11.Entry_11_2_2
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    (∀ n : ℕ, qPoch (q ^ 4) (q ^ 4) n * qPoch (-q) (q ^ 2) (n + 1) ≠ 0) ∧
    qPochInf (-q) q ≠ 0 ∧
    HasSum (fun n : ℕ => (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + 2 * n) / (qPoch (q ^ 4) (q ^ 4) n * qPoch (-q) (q ^ 2) (n + 1)))
      (rrH q / qPochInf (-q) q) := by
  have hpoch (a b : ℂ) (n : ℕ) : qPoch a b n = poch a b n := by
    rfl
  have hinf (a b : ℂ) :
      qPochInf a b = RNotes.qPochhammerInfinity a b := by
    rfl
  have hh (z : ℂ) : rrH z = H z := by
    rfl
  simp only [hpoch, hinf, hh]
  refine ⟨fun n => mul_ne_zero (poch4_ne hq n) (poch2_ne hq (n + 1)), ?_, ?_⟩
  · exact RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch (-q) q hq
      (RNotes.finiteQPoch_ne_zero_of_norm_lt_one (-q) q (by simpa using hq) hq)
  · change HasSum (A q) (H q / RNotes.qPochhammerInfinity (-q) q)
    have hB := summable_B q hq
    have hC := summable_C q hq
    let D : ℕ → ℂ := fun n => Nat.casesOn n 0 (fun m => C q m)
    have hDs : Summable D := by
      rw [← summable_nat_add_iff 1]
      simpa [D] using hC
    have hAeq : A q = (fun n => B q n + D n - C q n) := by
      funext n
      cases n with
      | zero => simp [D, A_zero q hq]
      | succ m => simp [D, A_succ q hq m]
    have hAs : Summable (A q) := by
      rw [hAeq]
      exact (hB.add hDs).sub hC
    have ht : (∑' n : ℕ, A q n) =
        H q / RNotes.qPochhammerInfinity (-q) q :=
      entry_11_2_2_part03 q hq
    rw [← ht]
    exact hAs.hasSum
