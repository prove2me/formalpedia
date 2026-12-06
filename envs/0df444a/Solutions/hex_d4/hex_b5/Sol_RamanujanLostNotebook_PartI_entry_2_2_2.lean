-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_2_2_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T05:14:12.705546+00:00
-- url     : https://prove2.me/submissions/038171b8-17f5-4b23-b8aa-bd3e453ec04f

import Definitions.hex_23.hex_49.Def_RamanujanLostNotebook_PartI_ch02_ch02S
import Definitions.hex_8e.hex_df.Def_RamanujanLostNotebook_PartI_ch02_ch02SReal
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH
import Definitions.hex_1b.hex_ef.Def_RNotes_PartI_Chapter02_Entry_2_2_2
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_2_2_2`

Title: Explicit S evaluation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Entry 2.2.2, p. 62.
Follows from: rnote theorem `RNotes.PartI.Chapter02.SignedCMPairs.entry_2_2_2_value_of_M57` (conditional on `M57At (cmBase 7)`, value about `RNotes.PartI.Chapter02.Entry_2_2_2.q₀`/`value`); the unconditional `RNotes.PartI.Chapter02.Entry_2_2_2.entry_2_2_2_value` uses `RNotes.PartI.Chapter02.Entry_2_2_2.M57At_axiom`; statement: none (`RNotes/PartI/Chapter02/Statements.lean` holds only source locators).
Difference: rnote does not prove the modular equation `RNotes.PartI.Chapter02.SignedCMPairs.M57At (cmBase 7)`; it is supplied by a declared `axiom` (and the axiom is declared after its use). No axiom-free proof of this node exists in rnote.
Difference: the rnote module wiring looks broken as written (unchecked, lake not run): `SignedCMPairs.lean` has a second import block mid-file that imports `Entry_2_2_2`, which itself imports `SignedCMPairs`, and `Entry_2_2_2.entry_2_2_2_of_M57` is defined by a call to its own name.
Difference: the evaluation point `exp(-π/√35)` (rnote `q (cmBase 7)`) and the printed value agree with rnote's `q₀` and `value`.
Difference: platform `ch02SReal q` is the real part of `q^(1/5) * rrH (-q) / rrG (-q)` (series quotient, real fifth root); rnote `RNotes.PartI.Chapter02.S q` is the `limUnder` of the continued-fraction approximants `srApprox q`. Link: `RNotes.PartI.Chapter03.RRThetaBridge.S_eq_rrUnit` (`S q = q^(1/5) * rrUnitR (-q)`) and `RNotes.PartI.Chapter03.RRThetaBridge.H_div_G_ofReal_eq_rrUnit`, plus agreement of platform `rrG`/`rrH` (`q ^ (n ^ 2)`, `qPoch q q n`) with rnote
`RNotes.PartI.Chapter03.G`/`H` (`q ^ (n * n)`, `RNotes.Upstream.finiteQPochhammer q n`), unchecked.
Difference: extra conjunct `rrG (-q₀) ≠ 0`, not in the rnote statement; rnote has `RNotes.PartI.Chapter03.RRConvergentBridge.G_ne_zero_disk` for its own `G`.
Difference: the node writes `Real.rpow x (1 / 5)` where rnote writes `x ^ ((1 : ℝ) / 5)` (same function).
Difference: extra elementary conjuncts (nonnegativity of the radicands, `Real.sqrt 35 ≠ 0`).
Note: the rnote module `RNotes.PartI.Chapter02.Entry_2_2_2` (or a module it imports) does not compile at the pinned toolchain, so it is not imported here; the stub compiles on its own. Import it once it builds.
-/
namespace RamanujanLostNotebook.PartI

private theorem entry222_poch_agree (q : ℂ) (n : ℕ) :
    qPoch q q n = RNotes.Upstream.finiteQPochhammer q n := by
  induction n with
  | zero =>
      simp [qPoch, RNotes.Upstream.finiteQPochhammer, RNotesQseries.qPochhammer]
  | succ n ih =>
      change (∏ k ∈ Finset.range (n + 1), (1 - q * q ^ k)) =
        RNotes.Upstream.finiteQPochhammer q n * (1 - q ^ (n + 1))
      rw [Finset.prod_range_succ]
      change qPoch q q n * (1 - q * q ^ n) = _
      rw [ih, pow_succ, mul_comm (q ^ n) q]

private theorem entry222_G_agree (q : ℂ) :
    rrG q = RNotes.PartI.Chapter03.G q := by
  unfold rrG RNotes.PartI.Chapter03.G
  apply tsum_congr
  intro n
  rw [entry222_poch_agree, pow_two]

private theorem entry222_H_agree (q : ℂ) :
    rrH q = RNotes.PartI.Chapter03.H q := by
  unfold rrH RNotes.PartI.Chapter03.H
  apply tsum_congr
  intro n
  rw [entry222_poch_agree, show n ^ 2 + n = n * (n + 1) by ring]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution  :
    (Real.sqrt (35)) ≠ 0 ∧
    (rrG (((-Real.exp (((-Real.pi) / Real.sqrt (35)))) : ℂ))) ≠ 0 ∧
    0 ≤ ((35 * (5 - (2 * Real.sqrt (5))))) ∧
    0 ≤ ((((5 * Real.sqrt (5)) - 7) + Real.sqrt ((35 * (5 - (2 * Real.sqrt (5))))))) ∧
    ch02SReal (Real.exp (((-Real.pi) / Real.sqrt (35)))) =
      Real.rpow ((((5 * Real.sqrt (5)) - 7) + Real.sqrt ((35 * (5 - (2 * Real.sqrt (5))))))) ((1 / 5)) := by
  let q : ℝ := RNotes.PartI.Chapter02.Entry_2_2_2.q₀
  have hroot : 0 < Real.sqrt (35 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hq : 0 < q := by
    change 0 < Real.exp (-Real.pi / Real.sqrt 35)
    exact Real.exp_pos _
  have hq1 : q < 1 := by
    change Real.exp (-Real.pi / Real.sqrt 35) < 1
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hroot
  have hdisk : ‖(-(q : ℂ))‖ < 1 := by
    simpa only [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq] using hq1
  have hG : rrG (-(q : ℂ)) ≠ 0 := by
    rw [entry222_G_agree]
    exact RNotes.PartI.Chapter03.RRConvergentBridge.G_ne_zero_disk _ hdisk
  have hs5 : (Real.sqrt (5 : ℝ)) ^ 2 = 5 :=
    Real.sq_sqrt (by norm_num)
  have h5lo : 2 < Real.sqrt (5 : ℝ) := by
    by_contra! hh
    have hm := mul_nonneg (sub_nonneg.mpr hh)
      (show 0 ≤ 2 + Real.sqrt (5 : ℝ) by positivity)
    nlinarith only [hm, hs5]
  have h5hi := RNotes.PartI.Chapter02.SignedCMPairs.sqrt5_bounds.2
  have hrad : 0 ≤ (35 * (5 - 2 * Real.sqrt 5) : ℝ) := by
    linarith only [h5hi]
  have houter : 0 ≤
      (5 * Real.sqrt 5 - 7 + Real.sqrt (35 * (5 - 2 * Real.sqrt 5)) : ℝ) := by
    linarith only [h5lo, Real.sqrt_nonneg (35 * (5 - 2 * Real.sqrt 5))]
  have hS : ch02SReal q = RNotes.PartI.Chapter02.Entry_2_2_2.value := by
    calc
      ch02SReal q =
          q ^ ((1 : ℝ) / 5) *
            (RNotes.PartI.Chapter03.H (-(q : ℂ)) /
              RNotes.PartI.Chapter03.G (-(q : ℂ))).re := by
        unfold ch02SReal ch02S
        rw [entry222_H_agree, entry222_G_agree, mul_div_assoc]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Real.rpow_eq_pow]
      _ = RNotes.PartI.Chapter02.S q :=
        (RNotes.PartI.Chapter02.S_eq_of_tendsto
          (RNotes.PartI.Chapter03.RRConvergentBridge.srApprox_tendsto_real_H_div_G
            q hq hq1)).symm
      _ = RNotes.PartI.Chapter02.Entry_2_2_2.value :=
        RNotes.PartI.Chapter02.Entry_2_2_2.entry_2_2_2_value
  simpa only [q, RNotes.PartI.Chapter02.Entry_2_2_2.q₀,
    RNotes.PartI.Chapter02.Entry_2_2_2.value, Complex.ofReal_neg, Real.rpow_eq_pow] using
    (And.intro hroot.ne' (And.intro hG (And.intro hrad (And.intro houter hS))))
