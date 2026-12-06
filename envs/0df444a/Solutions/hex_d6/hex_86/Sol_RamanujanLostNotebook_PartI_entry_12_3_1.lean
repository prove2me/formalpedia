-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_12_3_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:57:09.083986+00:00
-- url     : https://prove2.me/submissions/865440f4-7779-4ca5-8ac2-9e41714dbb28

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
import Definitions.hex_dd.hex_68.Def_RNotes_PartI_Chapter12_Entry_12_3_1
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_12_3_1`

Title: Odd-denominator Lambert series for a mock theta series.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 12, Entry 12.3.1, p. 265, eq. (12.3.1).
Follows from: `RNotes.PartI.Chapter12.Entry_12_3_1.entry_12_3_1 (q) (hq : ‖q‖ < 1)`, display (12.3.1). Note: do not use the Statements.lean definition of the same name: it writes `p := qPochhammerFactor`, a single factor `1 - a * q ^ n`, where the book has a finite product, so it is not the identity the entry theorem proves.
Difference: the node's nonvanishing hypotheses `hd*` are extra (not needed by the rnote theorem).
Difference: the node adds `Summable` conjuncts for its series; the rnote theorem is only the `tsum` equation, so summability must be proved separately.
Difference: rnote writes the right side as `1 / ramPsi (-q) * ∑' ...`, the node as `(∑' ...) / thetaPsi (-q)`.
Difference: rnote `poch` (`RNotes.PartI.Chapter12.PF.poch`) is the recursive `RNotes.Upstream.finiteQPoch`; platform `qPoch` is a `Finset.range` product; they are equal by `RNotes.finiteQPoch_eq_prod_range`.
Difference: rnote `ramPhi`/`ramPsi` (namespace `RNotes.PartI.Chapter12.PF`) have the same formulas as platform `thetaPhi`/`thetaPsi` (name only).
-/
namespace RamanujanLostNotebook.PartI

open Filter
open scoped BigOperators Topology

private theorem entry1231_qPoch_eq_finite (a Q : ℂ) (n : ℕ) :
    qPoch a Q n = RNotes.Upstream.finiteQPoch a Q n :=
  (RNotes.finiteQPoch_eq_prod_range a Q n).symm

private theorem entry1231_thetaPsi_eq (z : ℂ) :
    thetaPsi z = RNotes.PartI.Chapter12.PF.ramPsi z := by
  first
  | rfl
  | simp [thetaPsi, RNotes.PartI.Chapter12.PF.ramPsi, Nat.mul_comm]

private theorem entry1231_norm_sq_lt_one (q : ℂ) (hq : ‖q‖ < 1) :
    ‖q ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by decide)

private theorem entry1231_source_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => qPoch (-q) (q ^ 2) n *
      q ^ ((n + 1) ^ 2) / qPoch q (q ^ 2) (n + 1) ^ 2) := by
  have hQ := entry1231_norm_sq_lt_one q hq
  obtain ⟨A, hA⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound
      (-q) (q ^ 2) hQ
  obtain ⟨B, hB⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q (q ^ 2) hQ
      (RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one q (q ^ 2) hq hQ)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hgeom : Summable (fun n : ℕ => (A * (B * B)) * ‖q‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left _
  apply hgeom.of_norm_bounded
  intro n
  have hn : n ≤ (n + 1) ^ 2 := by
    nlinarith [Nat.zero_le n]
  have hp : ‖q‖ ^ ((n + 1) ^ 2) ≤ ‖q‖ ^ n :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le hn
  have hd :
      ‖(RNotes.Upstream.finiteQPoch q (q ^ 2) (n + 1) ^ 2)⁻¹‖ ≤ B * B := by
    rw [pow_two (RNotes.Upstream.finiteQPoch q (q ^ 2) (n + 1)),
      mul_inv, norm_mul]
    exact mul_le_mul (hB (n + 1)) (hB (n + 1)) (norm_nonneg _) hB0
  simp only [entry1231_qPoch_eq_finite, div_eq_mul_inv, norm_mul, norm_pow]
  calc
    _ ≤ (A * ‖q‖ ^ n) * (B * B) :=
      mul_le_mul
        (mul_le_mul (hA n) hp (pow_nonneg (norm_nonneg q) _) hA0)
        hd (norm_nonneg _) (mul_nonneg hA0 (pow_nonneg (norm_nonneg q) n))
    _ = (A * (B * B)) * ‖q‖ ^ n := by ring

private theorem entry1231_lambert_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (-1 : ℂ) ^ n * q ^ (2 * n ^ 2 + 3 * n + 1) /
      (1 - q ^ (2 * n + 1))) := by
  have hQ := entry1231_norm_sq_lt_one q hq
  have hpow_eq (n : ℕ) : q ^ (2 * n + 1) = q * (q ^ 2) ^ n := by
    rw [pow_succ', pow_mul]
  have hx : Tendsto (fun n : ℕ => q ^ (2 * n + 1)) atTop (𝓝 0) := by
    simp only [hpow_eq]
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := q)).mul
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ)
  have hsub : Tendsto (fun n : ℕ => (1 : ℂ) - q ^ (2 * n + 1))
      atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℂ))).sub hx
  have hi : Tendsto (fun n : ℕ => (1 - q ^ (2 * n + 1))⁻¹)
      atTop (𝓝 (1 : ℂ)⁻¹) :=
    hsub.inv₀ (by norm_num)
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hi).exists_norm_le
  have hb (n : ℕ) : ‖(1 - q ^ (2 * n + 1))⁻¹‖ ≤ C :=
    hC _ ⟨n, rfl⟩
  have hgeom : Summable (fun n : ℕ => C * ‖q‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C
  apply hgeom.of_norm_bounded
  intro n
  have hp : ‖q‖ ^ (2 * n ^ 2 + 3 * n + 1) ≤ ‖q‖ ^ n :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
  simp only [div_eq_mul_inv, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  calc
    _ ≤ ‖q‖ ^ n * C :=
      mul_le_mul hp (hb n) (norm_nonneg _) (pow_nonneg (norm_nonneg q) n)
    _ = C * ‖q‖ ^ n := mul_comm _ _

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter
open scoped BigOperators Topology
theorem solution (q : ℂ) (hq : ‖q‖ < 1)
    (hd0 : ∀ n : ℕ, (qPoch (q) ((q ^ 2)) ((n + 1))) ≠ 0)
    (hd1 : ∀ n : ℕ, (1 - (q ^ ((2 * n) + 1))) ≠ 0)
    (hd2 : (thetaPsi ((-q))) ≠ 0) :
    let s0 : ℕ → ℂ := fun n => (((qPoch ((-q)) ((q ^ 2)) (n)) * (q ^ ((n + 1) ^ 2))) / ((qPoch (q) ((q ^ 2)) ((n + 1))) ^ 2))
    let s1 : ℕ → ℂ := fun n => ((((-1 : ℂ) ^ n) * (q ^ (((2 * (n ^ 2)) + (3 * n)) + 1))) / (1 - (q ^ ((2 * n) + 1))))
    Summable s0 ∧ Summable s1 ∧
      (∑' n : ℕ, s0 n) = ((∑' n : ℕ, s1 n) / (thetaPsi ((-q)))) := by
  dsimp only
  refine ⟨entry1231_source_summable q hq, entry1231_lambert_summable q hq, ?_⟩
  simp only [entry1231_qPoch_eq_finite, entry1231_thetaPsi_eq]
  calc
    _ = (1 / RNotes.PartI.Chapter12.PF.ramPsi (-q)) *
        (∑' n : ℕ, ((-1 : ℂ) ^ n * q ^ (2 * n ^ 2 + 3 * n + 1) /
          (1 - q ^ (2 * n + 1)))) :=
      RNotes.PartI.Chapter12.Entry_12_3_1.entry_12_3_1 q hq
    _ = _ := by ring
