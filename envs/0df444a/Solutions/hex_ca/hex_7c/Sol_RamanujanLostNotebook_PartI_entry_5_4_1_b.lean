-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_5_4_1_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:22:36.241079+00:00
-- url     : https://prove2.me/submissions/d147576d-93ab-428c-996e-0b7f50ff881e

import Definitions.hex_be.hex_25.Def_RamanujanLostNotebook_PartI_ch05_ch05K
import Definitions.hex_be.hex_3a.Def_RamanujanLostNotebook_PartI_ch05_ch05T
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_e6.hex_2e.Def_RNotes_PartI_Chapter05_Entry_5_4_1
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_5_4_1_b`

Title: Product expression for the singular parameter at 47.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5, Entry 5.4.1, p. 138, eq. (5.4.5).
Follows from: `RNotes.PartI.Chapter05.Entry_5_4_1.entry_5_4_1_product` (equation (5.4.5)); no statement def (Chapter05 Statements.lean holds only a source-locator list).
Difference: hypotheses 0 < k, k < 1, ch05K (√(1-k^2)) / ch05K k = √47 vs rnote `RNotes.PartI.Chapter05.ClassInvariantDefs.IsSingularModulus 47 k` (the same three facts; ch05K and ClassInvariantDefs.completeEllipticK have the same integrand, ClassInvariantDefs.compl k = √(1-k^2)).
Difference: ch05T k (written with Real.rpow) vs rnote `Entry_5_4_1.t k` = 2^(1/3) (k · compl k)^(1/12); same formula up to unfolding.
Difference: extra conjunct Multipliable (fun j => 1 - q * (-q)^j); not in rnote, follows from 0 < q < 1 (unchecked).
Difference: qPochInf q (-q) vs `RNotes.qPochhammerInfinity q (-q)`; both are ∏' of 1 - a b^n (rnote via qPochhammerFactor), same up to unfolding.
Difference: the constant is one real cast (√2 · exp(-π√47/24) : ℝ) in the node vs a product of casts in rnote (push_cast).
-/
open Filter Topology
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (k : ℝ) (hk0 : 0 < k) (hk1 : k < 1)
    (hK : ch05K (Real.sqrt (1 - k ^ 2)) / ch05K k = Real.sqrt 47) :
    let q : ℂ := (Real.exp (-Real.pi * Real.sqrt 47) : ℝ)
    Multipliable (fun j : ℕ => 1 - q * (-q) ^ j) ∧
      (ch05T k : ℂ) = (Real.sqrt 2 * Real.exp (-Real.pi * Real.sqrt 47 / 24) : ℝ) *
        qPochInf q (-q) := by
  have hk : RNotes.PartI.Chapter05.ClassInvariantDefs.IsSingularModulus 47 k := by
    refine ⟨hk0, hk1, ?_⟩
    simpa only [RNotes.PartI.Chapter05.ClassInvariantDefs.compl,
      RNotes.PartI.Chapter05.ClassInvariantDefs.completeEllipticK, ch05K] using hK
  let q : ℂ := (Real.exp (-Real.pi * Real.sqrt 47) : ℝ)
  have hneg : -Real.pi * Real.sqrt 47 < 0 :=
    mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos)
      (Real.sqrt_pos.2 (by norm_num))
  have hq : ‖-q‖ < 1 := by
    change ‖-(Real.exp (-Real.pi * Real.sqrt 47) : ℂ)‖ < 1
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr hneg
  have hmul : Multipliable (fun j : ℕ => 1 - q * (-q) ^ j) := by
    change Multipliable (RNotes.qPochhammerFactor q (-q))
    exact (RNotes.qPochhammer_converges q (-q) hq).multipliable
  have ht : ch05T k = RNotes.PartI.Chapter05.Entry_5_4_1.t k := rfl
  change Multipliable (fun j : ℕ => 1 - q * (-q) ^ j) ∧
    (ch05T k : ℂ) = (Real.sqrt 2 * Real.exp (-Real.pi * Real.sqrt 47 / 24) : ℝ) *
      qPochInf q (-q)
  refine ⟨hmul, ?_⟩
  simpa only [ht, q, qPochInf, RNotes.qPochhammerInfinity,
    RNotes.qPochhammerFactor, Complex.ofReal_mul] using
    (RNotes.PartI.Chapter05.Entry_5_4_1.entry_5_4_1_product k hk)
