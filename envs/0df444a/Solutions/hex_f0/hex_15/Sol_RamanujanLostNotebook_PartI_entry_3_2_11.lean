-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_3_2_11
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:20:48.098942+00:00
-- url     : https://prove2.me/submissions/ebfc833f-bf42-4340-a705-d8d9402a46a9

import Definitions.hex_17.hex_09.Def_RamanujanLostNotebook_PartI_ch03_ch03Continuants
import Definitions.hex_2c.hex_db.Def_RamanujanLostNotebook_PartI_ch03_ch03Convergent
import Definitions.hex_9c.hex_bb.Def_RamanujanLostNotebook_PartI_ch03_ch03RRConverges
import Definitions.hex_c9.hex_70.Def_RamanujanLostNotebook_PartI_ch03_ch03RRF
import Definitions.hex_14.hex_e4.Def_RamanujanLostNotebook_PartI_ch03_ch03SequenceValue
import Definitions.hex_2e.hex_fa.Def_RNotes_PartI_Chapter03_Entry_3_2_11
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_3_2_11`

Title: Rogers modular equation 3.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Entry 3.2.11, p. 92.
Follows from: rnote theorem `RNotes.PartI.Chapter03.Entry_3_2_11.entry_3_2_11` (real: `u = R q`, `v = R (q ^ 3)`, `0 < q < 1`); conditional variant `RNotes.PartI.Chapter03.RRUnitBridge.entry_3_2_11_from_unit`; statement: none (`RNotes/PartI/Chapter03/Statements.lean` holds only source locators).
Difference: the node is stated for complex `r` (or `q`) with `‖r‖ < 1`, using `r * ch03RRF (r ^ 5)` as `R(q)`; rnote proves only the real case `0 < q < 1` with the real `RNotes.PartI.Chapter02.R`. The node therefore does not follow from rnote except on the positive real segment (take `r = q^(1/5)`); the complex case needs a new proof. Here `v = r ^ 3 * ch03RRF (r ^ 15)`; `r = 0` is allowed.
Difference: extra conjuncts `ch03RRConverges (r ^ 5)`, `ch03RRConverges (r ^ 15)`.
Difference: platform `ch03RRF q` is `ch03SequenceValue` (chosen limit, `0` if divergent) of the forward-continuant convergents `ch03Convergent (fun k => q ^ k)`; rnote `RNotes.PartI.Chapter03.F q` is `limUnder` of the backward-evaluated approximants `Fapprox q n = 1 / cfTail q n 0`. Bridge material: `RNotes.PartI.Chapter03.RRConvergentBridge.K` (forward continuant), `RRConvergentBridge.Fapprox_eq_schur_of_regular`, `RRConvergentBridge.eventually_Fapprox_eq_schur`,
`RRConvergentBridge.Fapprox_tendsto_H_div_G`, `RRConvergentBridge.F_eq_H_div_G`; index alignment of the platform convergent with `Fapprox` is unchecked.
-/
namespace RamanujanLostNotebook.PartI

open Filter
open scoped Topology
open RNotes.PartI.Chapter03.RRConvergentBridge
  (K K_step K_eq_rrPoly K_eq_rrPolyH schur_quotient_tendsto)
open RNotes.PartI.Chapter03.RRThetaBridge
  (rrUnitC H_div_G_eq_rrUnitC)
open RNotesQseries.PartII.Ch07 (rrPoly rrPolyH)

private theorem p3211_state (q : ℂ) (n : ℕ) :
    ch03Continuants (fun k : ℕ => q ^ k) (n + 1) =
      ((K q 0 (n + 1), K q 0 (n + 2)),
       (K q 1 n, K q 1 (n + 1))) := by
  induction n with
  | zero => simp [ch03Continuants, K]
  | succ n ih =>
      rw [ch03Continuants, ih]
      change
        ((K q 0 (n + 2), K q 0 (n + 2) + q ^ (n + 2) * K q 0 (n + 1)),
         (K q 1 (n + 1), K q 1 (n + 1) + q ^ (n + 2) * K q 1 n)) =
        ((K q 0 (n + 2), K q 0 (n + 3)),
         (K q 1 (n + 1), K q 1 (n + 2)))
      have ha : K q 0 (n + 3) =
          K q 0 (n + 2) + q ^ (n + 2) * K q 0 (n + 1) := by
        simpa only [Nat.zero_add] using K_step q 0 (n + 1)
      have hb : K q 1 (n + 2) =
          K q 1 (n + 1) + q ^ (n + 2) * K q 1 n := by
        simpa only [show 1 + n + 1 = n + 2 by omega] using K_step q 1 n
      rw [ha, hb]

private theorem p3211_convergent (q : ℂ) (n : ℕ) :
    ch03Convergent (fun k : ℕ => q ^ k) n =
      rrPolyH q n / rrPoly q (n + 1) := by
  rw [← K_eq_rrPolyH, ← K_eq_rrPoly]
  cases n with
  | zero => simp [ch03Convergent, ch03Continuants, K]
  | succ n => rw [ch03Convergent, p3211_state q n]

private theorem p3211_fraction (q : ℂ) (hq : ‖q‖ < 1) :
    ch03RRConverges q ∧ ch03RRF q = rrUnitC q := by
  classical
  have he : ch03Convergent (fun k : ℕ => q ^ k) =
      (fun n : ℕ => rrPolyH q n / rrPoly q (n + 1)) := by
    funext n
    exact p3211_convergent q n
  have ht : Tendsto (ch03Convergent (fun k : ℕ => q ^ k)) atTop
      (𝓝 (rrUnitC q)) := by
    rw [he, ← H_div_G_eq_rrUnitC q hq]
    exact schur_quotient_tendsto q hq
  have hex : ∃ z : ℂ,
      Tendsto (ch03Convergent (fun k : ℕ => q ^ k)) atTop (𝓝 z) :=
    ⟨rrUnitC q, ht⟩
  have hv : ch03RRF q = rrUnitC q := by
    unfold ch03RRF ch03SequenceValue
    rw [dif_pos hex]
    exact tendsto_nhds_unique (Classical.choose_spec hex) ht
  refine ⟨?_, hv⟩
  unfold ch03RRConverges
  rw [hv]
  exact ht

private theorem p3211_norm_pow (r : ℂ) (hr : ‖r‖ < 1)
    (n : ℕ) (hn : n ≠ 0) : ‖r ^ n‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg r) hr hn

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter
open scoped Topology
open RNotes.PartI.Chapter03.RRConvergentBridge
  (K K_step K_eq_rrPoly K_eq_rrPolyH schur_quotient_tendsto)
open RNotes.PartI.Chapter03.RRThetaBridge
  (rrUnitC H_div_G_eq_rrUnitC)
open RNotesQseries.PartII.Ch07 (rrPoly rrPolyH)
theorem solution (r : ℂ) (hr : ‖r‖ < 1) :
  let u : ℂ := r * ch03RRF (r ^ 5)
  let v : ℂ := r ^ 3 * ch03RRF (r ^ 15)
  (ch03RRConverges (r ^ 5)) ∧
  (ch03RRConverges (r ^ 15)) ∧
  ((v - u ^ 3) * (1 + u * v ^ 3) = 3 * u ^ 2 * v ^ 2) := by
  dsimp only
  have hr5 := p3211_norm_pow r hr 5 (by decide)
  have hr15 := p3211_norm_pow r hr 15 (by decide)
  obtain ⟨hc5, hf5⟩ := p3211_fraction (r ^ 5) hr5
  obtain ⟨hc15, hf15⟩ := p3211_fraction (r ^ 15) hr15
  refine ⟨hc5, hc15, ?_⟩
  by_cases hr0 : r = 0
  · simp [hr0]
  · have hunit :=
      RNotes.PartI.Chapter03.RRDegreeThreeTheta.degreeThree_unitC
        (r ^ 5) (pow_ne_zero 5 hr0) hr5
    dsimp only at hunit
    rw [show (r ^ 5) ^ 3 = r ^ 15 by ring] at hunit
    rw [hf5, hf15]
    linear_combination r ^ 3 * hunit
