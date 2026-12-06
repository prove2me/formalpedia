-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_11_2_1_c
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:50:37.773654+00:00
-- url     : https://prove2.me/submissions/fd2212e1-414f-48de-b057-0d171db436f3

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_9d.hex_39.Def_RNotes_PartI_Chapter11_Entry_11_2_1
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_11_2_1_c`

Title: Rogers–Ramanujan–Slater series identity (11.2.3).
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 11, Entry 11.2.1, p. 252, eq. (11.2.3).
Follows from: `RNotes.PartI.Chapter11.Entry_11_2_1.entry_11_2_1_part03` (module `RNotes.PartI.Chapter11.Entry_11_2_1`), which proves the statement def `RNotes.PartI.Chapter11.Entry_11_2_1.part03` of `RNotes/PartI/Chapter11/Statements.lean`, display (11.2.3); this node is part 03 of the four parts of Entry 11.2.1.
Difference: the rnote theorem gives a `tsum` equation under `printedDomain q` (that is `‖q‖ < 1`); the node asks for `HasSum`, so summability of the left-hand series must be proved separately.
Difference: the node adds the conjuncts `qPoch q q (2 * n) ≠ 0` and `qPochInf q (q ^ 2) ≠ 0`, absent from the rnote statement (they follow from `‖q‖ < 1`).
Difference: rnote `poch`, `qPochhammerInfinity` (product of `qPochhammerFactor a q n = 1 - a * q ^ n`) and `G`/`H` are the platform `qPoch`, `qPochInf` and `rrG`/`rrH` with the same formulas; they differ only in name.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    (∀ n : ℕ, qPoch q q (2 * n) ≠ 0) ∧
    qPochInf q (q ^ 2) ≠ 0 ∧
    HasSum (fun n : ℕ => q ^ (n ^ 2 + n) / qPoch q q (2 * n))
      (rrG (-q) / qPochInf q (q ^ 2)) := by
  have hPoch (a t : ℂ) (n : ℕ) :
      qPoch a t n = RNotes.PartI.Chapter11.poch a t n := by
    rfl
  have hInf (a t : ℂ) :
      qPochInf a t = RNotes.qPochhammerInfinity a t := by
    rfl
  have hG (t : ℂ) : rrG t = RNotes.PartI.Chapter11.G t := by
    unfold rrG RNotes.PartI.Chapter11.G
    simp only [hPoch]
  have hF (a t : ℂ) (n : ℕ) :
      qPoch a t n = RNotes.Upstream.finiteQPoch a t n := by
    simpa only [qPoch] using (RNotes.finiteQPoch_eq_prod_range a t n).symm
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hP : qPochInf q (q ^ 2) ≠ 0 := by
    rw [hInf]
    exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one q (q ^ 2) hq hq2
  have hEuler : RNotes.qPochhammerInfinity q q ≠ 0 :=
    RNotes.eulerPochhammerInfinity_ne_zero q hq
  obtain ⟨C, hC⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q q hq hEuler
  have hgeom : Summable (fun n : ℕ => C * ‖q‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C
  have hs : Summable (fun n : ℕ => q ^ (n ^ 2 + n) / qPoch q q (2 * n)) := by
    refine Summable.of_norm_bounded hgeom ?_
    intro n
    change ‖q ^ (n ^ 2 + n) / qPoch q q (2 * n)‖ ≤ C * ‖q‖ ^ n
    rw [hF, div_eq_mul_inv, norm_mul, norm_pow]
    have hn : n ≤ n ^ 2 + n := by omega
    calc
      ‖q‖ ^ (n ^ 2 + n) * ‖(RNotes.Upstream.finiteQPoch q q (2 * n))⁻¹‖ ≤
          ‖q‖ ^ n * ‖(RNotes.Upstream.finiteQPoch q q (2 * n))⁻¹‖ :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one (norm_nonneg q) hq.le hn) (norm_nonneg _)
      _ ≤ ‖q‖ ^ n * C :=
        mul_le_mul_of_nonneg_left (hC (2 * n)) (pow_nonneg (norm_nonneg q) n)
      _ = C * ‖q‖ ^ n := mul_comm _ _
  have he : (∑' n : ℕ, (q ^ (n ^ 2 + n) / qPoch q q (2 * n))) =
      rrG (-q) / qPochInf q (q ^ 2) := by
    simp only [hPoch, hInf, hG]
    have h := RNotes.PartI.Chapter11.Entry_11_2_1.entry_11_2_1_part03 q
    unfold RNotes.PartI.Chapter11.Entry_11_2_1.part03 at h
    exact h hq
  refine ⟨?_, hP, ?_⟩
  · intro n
    rw [hF]
    exact RNotes.finiteEulerPochhammer_ne_zero q hq (2 * n)
  · rw [← he]
    exact hs.hasSum
