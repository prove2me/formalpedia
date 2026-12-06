-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_3_2_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:20:42.985401+00:00
-- url     : https://prove2.me/submissions/66b9678e-f53e-4f6f-8db6-787aea81f679

import Definitions.hex_17.hex_09.Def_RamanujanLostNotebook_PartI_ch03_ch03Continuants
import Definitions.hex_2c.hex_db.Def_RamanujanLostNotebook_PartI_ch03_ch03Convergent
import Definitions.hex_b0.hex_26.Def_RamanujanLostNotebook_PartI_ch03_ch03G1
import Definitions.hex_0a.hex_f3.Def_RamanujanLostNotebook_PartI_ch03_ch03H1
import Definitions.hex_9c.hex_bb.Def_RamanujanLostNotebook_PartI_ch03_ch03RRConverges
import Definitions.hex_c9.hex_70.Def_RamanujanLostNotebook_PartI_ch03_ch03RRF
import Definitions.hex_14.hex_e4.Def_RamanujanLostNotebook_PartI_ch03_ch03SequenceValue
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_1d.hex_8d.Def_RNotes_PartI_Chapter03_Entry_3_2_1
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_3_2_1`

Title: Normalized fraction and the alternate Rogers series.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Entry 3.2.1, p. 86.
Follows from: rnote theorems `RNotes.PartI.Chapter03.RRBridge.F_eq_ratio` (`F q = H q / G q`) and `RNotes.PartI.Chapter03.RRBridge.common_multiplier` (`G = (-q^2; q^2)_∞ G1`, `H = (-q^2; q^2)_∞ H1`), with `RRBridge.G1_div_H1_eq`, `RRBridge.Fapprox_tendsto`, `RRBridge.G_ne`, `RRBridge.H1_ne` (all in module `RNotes.PartI.Chapter03.Entry_3_2_1`); rnote's registered entry theorem is `RNotes.PartI.Chapter03.Entry_3_2_1.entry_3_2_1_corrected`; statement: none
(`RNotes/PartI/Chapter03/Statements.lean` holds only source locators).
Difference: the printed entry `G1/H1 = F` is refuted in rnote (`RNotes.PartI.Chapter03.Entry_3_2_1.not_literalStatement`). The node states the corrected `H1/G1 = F`; rnote's `entry_3_2_1_corrected` states the reciprocal form (`1 / Fapprox q n → G1 q / H1 q`, under an `H1 q ≠ 0` hypothesis that `RRBridge.H1_ne` discharges).
Difference: extra conjuncts: summability of both `G1`/`H1` series, `ch03RRConverges q`, `ch03G1 q ≠ 0` (from `common_multiplier` and `RRBridge.G_ne`), and `qPoch (q^4) (q^4) j ≠ 0`.
Difference: platform series use `q ^ (n ^ 2)` and `qPoch` while rnote uses `q ^ (n * n)` and `RNotes.Upstream.finiteQPochhammer`/`finiteQPoch` (upstream library abbreviations; agreement unchecked); `qPochInf` versus rnote `poch = RNotes.qPochhammerInfinity` (same product `∏' (1 - a * q ^ k)`).
Difference: platform `ch03RRF q` is `ch03SequenceValue` (chosen limit, `0` if divergent) of the forward-continuant convergents `ch03Convergent (fun k => q ^ k)`; rnote `RNotes.PartI.Chapter03.F q` is `limUnder` of the backward-evaluated approximants `Fapprox q n = 1 / cfTail q n 0`. Bridge material: `RNotes.PartI.Chapter03.RRConvergentBridge.K` (forward continuant), `RRConvergentBridge.Fapprox_eq_schur_of_regular`, `RRConvergentBridge.eventually_Fapprox_eq_schur`,
`RRConvergentBridge.Fapprox_tendsto_H_div_G`, `RRConvergentBridge.F_eq_H_div_G`; index alignment of the platform convergent with `Fapprox` is unchecked.
-/
namespace RamanujanLostNotebook.PartI

open Filter
open scoped Topology
open RNotes.PartI.Chapter03 (G H G1 H1 poch)
open RNotes.PartI.Chapter03.RRBridge (d d_right)
open RNotesQseries.PartII.Ch07 (rrPoly rrPolyH)

private theorem p321_poch (a b : ℂ) (n : ℕ) :
    qPoch a b n = RNotes.Upstream.finiteQPoch a b n := by
  exact (RNotes.finiteQPoch_eq_prod_range a b n).symm

private theorem p321_G1 (q : ℂ) : ch03G1 q = G1 q := by
  unfold ch03G1 G1
  apply tsum_congr
  intro n
  rw [p321_poch, pow_two]

private theorem p321_H1 (q : ℂ) : ch03H1 q = H1 q := by
  unfold ch03H1 H1
  apply tsum_congr
  intro n
  rw [p321_poch]

private theorem p321_four (q : ℂ) (hq : ‖q‖ < 1) : ‖q ^ 4‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by decide)

/-- The inverse finite Euler products at base q^4 are uniformly bounded.
Every exponent at least n therefore gives a summable series. -/
private theorem p321_summable (q : ℂ) (hq : ‖q‖ < 1)
    (m : ℕ → ℕ) (hm : ∀ n, n ≤ m n) :
    Summable (fun n : ℕ => q ^ (m n) / qPoch (q ^ 4) (q ^ 4) n) := by
  have h4 := p321_four q hq
  obtain ⟨C, hC⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 4) (q ^ 4) h4
      (RNotes.eulerPochhammerInfinity_ne_zero (q ^ 4) h4)
  have hs : Summable (fun n : ℕ => C * ‖q‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C
  refine hs.of_norm_bounded ?_
  intro n
  rw [p321_poch, div_eq_mul_inv, norm_mul, norm_pow]
  have hp : ‖q‖ ^ (m n) ≤ ‖q‖ ^ n :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (hm n)
  calc
    _ ≤ ‖q‖ ^ n * C :=
      mul_le_mul hp (hC n) (norm_nonneg _) (pow_nonneg (norm_nonneg q) n)
    _ = C * ‖q‖ ^ n := mul_comm _ _

/-- The state at depth n+1, including both previous continuants.
The exceptional B_{-1}=0 is handled by the initial step. -/
private theorem p321_state (q : ℂ) (n : ℕ) :
    ch03Continuants (fun k : ℕ => q ^ k) (n + 1) =
      ((d q (n + 1) 0, d q (n + 2) 0),
       (d q n 1, d q (n + 1) 1)) := by
  induction n with
  | zero => simp [ch03Continuants, d]
  | succ n ih =>
      rw [ch03Continuants, ih]
      change
        ((d q (n + 2) 0, d q (n + 2) 0 + q ^ (n + 2) * d q (n + 1) 0),
         (d q (n + 1) 1, d q (n + 1) 1 + q ^ (n + 2) * d q n 1)) =
        ((d q (n + 2) 0, d q (n + 3) 0),
         (d q (n + 1) 1, d q (n + 2) 1))
      simp only [show n + 3 = (n + 1) + 2 by omega,
        d_right q (n + 1) 0, d_right q n 1,
        Nat.zero_add, show 1 + n + 1 = n + 2 by omega]

private theorem p321_convergent_d (q : ℂ) (n : ℕ) :
    ch03Convergent (fun k : ℕ => q ^ k) n =
      d q n 1 / d q (n + 1) 0 := by
  cases n with
  | zero => simp [ch03Convergent, ch03Continuants, d]
  | succ n => rw [ch03Convergent, p321_state q n]

private theorem p321_convergent_limit (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (ch03Convergent (fun k : ℕ => q ^ k)) atTop (𝓝 (H q / G q)) := by
  have he : ch03Convergent (fun k : ℕ => q ^ k) =
      (fun n : ℕ => rrPolyH q n / rrPoly q (n + 1)) := by
    funext n
    rw [p321_convergent_d, RNotes.PartI.Chapter03.RRBridge.d_eq_rrPolyH,
      RNotes.PartI.Chapter03.RRBridge.d_eq_rrPoly]
  rw [he]
  have hd : Tendsto (fun n : ℕ => rrPoly q (n + 1)) atTop (𝓝 (G q)) :=
    (RNotes.PartI.Chapter03.RRBridge.rrPoly_tendsto_G q hq).comp
      (Filter.tendsto_add_atTop_nat 1)
  exact (RNotes.PartI.Chapter03.RRBridge.rrPolyH_tendsto_H q hq).div hd
    (RNotes.PartI.Chapter03.RRBridge.G_ne q hq)

private theorem p321_value (q : ℂ) (hq : ‖q‖ < 1) :
    ch03RRF q = H q / G q := by
  classical
  have ht := p321_convergent_limit q hq
  have hex : ∃ z : ℂ,
      Tendsto (ch03Convergent (fun k : ℕ => q ^ k)) atTop (𝓝 z) :=
    ⟨H q / G q, ht⟩
  unfold ch03RRF ch03SequenceValue
  rw [dif_pos hex]
  exact tendsto_nhds_unique (Classical.choose_spec hex) ht

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter
open scoped Topology
open RNotes.PartI.Chapter03 (G H G1 H1 poch)
open RNotes.PartI.Chapter03.RRBridge (d d_right)
open RNotesQseries.PartII.Ch07 (rrPoly rrPolyH)
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    (Summable (fun n : ℕ => q ^ (n ^ 2) / qPoch (q ^ 4) (q ^ 4) n)) ∧
    (Summable (fun n : ℕ => q ^ (n * (n + 2)) / qPoch (q ^ 4) (q ^ 4) n)) ∧
    (ch03RRConverges q) ∧
    ((ch03G1 q) ≠ 0) ∧
    (∀ j : ℕ, qPoch (q ^ 4) (q ^ 4) j ≠ 0) ∧
    (ch03H1 q / ch03G1 q = ch03RRF q) := by
  have hsG : Summable (fun n : ℕ => q ^ (n ^ 2) / qPoch (q ^ 4) (q ^ 4) n) := by
    apply p321_summable q hq
    intro n
    cases n with
    | zero => simp
    | succ n =>
        have h : 1 ≤ n + 1 := by omega
        simpa only [pow_two, mul_one] using Nat.mul_le_mul_left (n + 1) h
  have hsH : Summable (fun n : ℕ => q ^ (n * (n + 2)) / qPoch (q ^ 4) (q ^ 4) n) := by
    apply p321_summable q hq
    intro n
    have h : 1 ≤ n + 2 := by omega
    simpa only [mul_one] using Nat.mul_le_mul_left n h
  have h4 := p321_four q hq
  have hden (j : ℕ) : qPoch (q ^ 4) (q ^ 4) j ≠ 0 := by
    rw [p321_poch]
    exact RNotes.finiteEulerPochhammer_ne_zero (q ^ 4) h4 j
  obtain ⟨hg, hh⟩ := RNotes.PartI.Chapter03.RRBridge.common_multiplier q hq
  have hG0 := RNotes.PartI.Chapter03.RRBridge.G_ne q hq
  have hG1 : G1 q ≠ 0 := by
    intro hz
    apply hG0
    rw [hg, hz, mul_zero]
  have hP : poch (-(q ^ 2)) (q ^ 2) ≠ 0 := by
    intro hz
    apply hG0
    rw [hg, hz, zero_mul]
  have hratio : H1 q / G1 q = H q / G q := by
    rw [hg, hh]
    field_simp [hP, hG1] <;> ring
  have hv := p321_value q hq
  have hconv : ch03RRConverges q := by
    unfold ch03RRConverges
    rw [hv]
    exact p321_convergent_limit q hq
  refine ⟨hsG, hsH, hconv, ?_, hden, ?_⟩
  · rw [p321_G1]
    exact hG1
  · rw [p321_H1, p321_G1, hv]
    exact hratio
