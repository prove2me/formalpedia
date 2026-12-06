-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_12_2_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T20:23:16.32964+00:00
-- url     : https://prove2.me/submissions/5eeb93b0-5875-4efb-bc97-4cb5ba2317a0

import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_9f.hex_d8.Def_RNotes_PartI_Chapter12_Entry_12_2_2
import Definitions.hex_e4.hex_e7.Def_RNotes_PartIII_Chapter03_Entry_3_2_1
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_12_2_2`

Title: Reciprocal theta partial fraction expansion.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 12, Entry 12.2.2, p. 264, eq. (12.2.9).
Follows from: NOT from the imported module. `RNotes.PartI.Chapter12.Entry_12_2_2` proves the identity only at special parameters (`series_neg_one_product` at `c = -1`, `series_neg_q_neg_zpow` along `c = -q^(-m)`, and `series_neg_i_product` in `Entry_12_2_2_NegI` at `c = -i`); its statement def `RNotes.PartI.Chapter12.entry_12_2_2` has no proof in rnote. The general identity is `RNotes.PartIII.Chapter03.Entry_3_2_1.normalized_of_regular` (`bilateralLambert z q =
normalizedProduct z q` under `RegularDomain z q`: `‖q‖ < 1`, `q ≠ 0`, `z ≠ 0`, `1 - z * q ^ k ≠ 0` for all `k : ℤ`), with summability from `summable_lambertTerm`; that module `RNotes.PartIII.Chapter03.Entry_3_2_1` must be added to the imports.
Difference: the hypotheses of `RegularDomain` are exactly the node's `hq`, `hq0`, `ha`, `hd0`; `hd1` is extra.
Difference: `normalizedProduct z q` is `eulerFunction q ^ 2 / ((1 - z) * (q * z; q)_∞ * (q / z; q)_∞)`; the node has `qPochInf q q ^ 2 / (qPochInf a q * qPochInf (q / a) q)`; relate by `qPochhammerInfinity_head_shift` (`(z; q)_∞ = (1 - z) (q z; q)_∞`) and `eulerFunction q = qPochhammerInfinity q q`.
Difference: the rnote summand `rho q k / (1 - z * q ^ k)` uses the natural exponent `thetaForwardExponent k` (`Int.toNat (k * (k + 1) / 2)`); the node uses the integer exponent `(n * (n + 1)) / 2` (zpow); termwise equal (`triangularExponent_cast`).
Difference: the node adds `Summable s0`; use `summable_lambertTerm`.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (a : ℂ) (ha : a ≠ 0)
    (hd0 : ∀ n : ℤ, (1 - (a * (q ^ n))) ≠ 0)
    (hd1 : ((qPochInf (a) (q)) * (qPochInf ((q / a)) (q))) ≠ 0) :
    let s0 : ℤ → ℂ := fun n => ((((-1 : ℂ) ^ n) * (q ^ ((n * (n + 1)) / 2))) / (1 - (a * (q ^ n))))
    Summable s0 ∧
      (∑' n : ℤ, s0 n) = (((qPochInf (q) (q)) ^ 2) / ((qPochInf (a) (q)) * (qPochInf ((q / a)) (q)))) := by
  have hreg : RNotes.PartIII.Chapter03.Entry_3_2_1.RegularDomain a q :=
    ⟨hq, hq0, ha, hd0⟩
  have hterm :
      (fun n : ℤ => (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) /
        (1 - a * q ^ n)) =
        RNotes.PartIII.Chapter03.Entry_3_2_1.lambertTerm a q := by
    funext n
    unfold RNotes.PartIII.Chapter03.Entry_3_2_1.lambertTerm
    rw [RNotes.PartIII.Chapter03.Entry_3_2_1.rho_eq_zpow]
  dsimp only
  rw [hterm]
  refine ⟨RNotes.PartIII.Chapter03.Entry_3_2_1.summable_lambertTerm
    a q hq hq0 ha, ?_⟩
  change RNotes.PartIII.Chapter03.Entry_3_2_1.bilateralLambert a q = _
  rw [RNotes.PartIII.Chapter03.Entry_3_2_1.normalized_of_regular a q hreg]
  unfold RNotes.PartIII.Chapter03.Entry_3_2_1.normalizedProduct RNotes.eulerFunction
  rw [← RNotes.PartIII.Chapter03.Entry_3_2_1.qPochhammerInfinity_head_shift a q hq] <;>
    rfl
