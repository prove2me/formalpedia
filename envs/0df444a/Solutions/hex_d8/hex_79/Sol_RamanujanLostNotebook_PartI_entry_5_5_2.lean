-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_5_5_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:54:31.697716+00:00
-- url     : https://prove2.me/submissions/a4ce825a-607b-4673-8b1c-8b02d3694ff0

import Definitions.hex_48.hex_c9.Def_RamanujanLostNotebook_PartI_ch05_ch05Continuants
import Definitions.hex_9f.hex_ac.Def_RamanujanLostNotebook_PartI_ch05_ch05P
import Definitions.hex_82.hex_a4.Def_RamanujanLostNotebook_PartI_ch05_ch05PairContract
import Definitions.hex_da.hex_da.Def_RamanujanLostNotebook_PartI_ch05_ch05PairNumer
import Definitions.hex_d4.hex_91.Def_RamanujanLostNotebook_PartI_ch05_ch05Q
import Definitions.hex_3e.hex_89.Def_RNotes_PartI_Chapter05_Entry_5_5_2
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_5_5_2`

Title: Odd contraction of the paired fraction.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5, Entry 5.5.2, p. 142, eq. (5.5.5).
Follows from: `RNotes.PartI.Chapter05.Entry_5_5_2.entry_5_5_2` (odd-part identity), value form `RNotes.PartI.Chapter05.Entry_5_5_2.entry_5_5_2_value`; no statement def (Chapter05 Statements.lean holds only a source-locator list).
Difference: ch05PairNumer a = rnote `Entry_5_5_2.bL a`, ch05PairContract a = `Entry_5_5_2.βR a` (same bodies).
Difference: the side written as 1 + K(...) is ch05P 1 / ch05Q 1 in the node, while rnote writes its numerator as cfQ + cfP and its denominator as cfQ; ch05P 1 = cfQ + cfP follows by linearity of the recurrence in the initial pair (unchecked in Lean).
Difference: continued fractions use the platform ch05P b0 a b / ch05Q b0 a b (continuant pairs with P_(-1)=1, P_0=b0, Q_(-1)=0, Q_0=1) vs rnote `RNotes.PartI.Chapter05.ContinuedFractionDefs.cfP`/`cfQ` (and `P`/`Q` = cfP/cfQ with denominators 1); same recurrence, so ch05P 0 = cfP and ch05Q b0 = cfQ by induction (unchecked in Lean).
Difference: extra conjunct (equivalence of limits of the two approximant sequences when the contracted denominators are eventually nonzero); not in rnote, follows from eventual equality of approximants (value theorem plus Filter.tendsto_congr').
Difference: rnote is stated over any commutative ring (field for the value form); the node is over ℂ.
-/
open Filter Topology
namespace RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter05.ContinuedFractionDefs

-- The platform stores the two consecutive continuants separately, whereas
-- gpq stores their numerator/denominator pairs.  Account for the initial b0.
private lemma e552_continuants (b0 : ℂ) (a b : ℕ → ℂ) (n : ℕ) :
    ch05Continuants b0 a b n =
      (((gpq a b n).1 + b0 * (gpq a b n).2,
        (gpq a b (n+1)).1 + b0 * (gpq a b (n+1)).2),
       ((gpq a b n).2, (gpq a b (n+1)).2)) := by
  induction n with
  | zero =>
    simp [ch05Continuants, gpq]
  | succ n ih =>
    have hstep : gpq a b (n+1+1) =
        b (n+1) • gpq a b (n+1) + a (n+1) • gpq a b n := rfl
    change ch05Continuants b0 a b (n+1) =
      (((gpq a b (n+1)).1 + b0 * (gpq a b (n+1)).2,
        (gpq a b (n+1+1)).1 + b0 * (gpq a b (n+1+1)).2),
       ((gpq a b (n+1)).2, (gpq a b (n+1+1)).2))
    rw [ch05Continuants, ih, hstep]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    congr 2 <;> ring

private lemma e552_P_zero (a b : ℕ → ℂ) (n : ℕ) :
    ch05P 0 a b n = cfP a b n := by
  simp only [ch05P, e552_continuants, cfP, zero_mul, add_zero]

private lemma e552_P_one (a b : ℕ → ℂ) (n : ℕ) :
    ch05P 1 a b n = cfQ a b n + cfP a b n := by
  simp only [ch05P, e552_continuants, cfQ, cfP, one_mul]
  exact add_comm _ _

private lemma e552_Q (b0 : ℂ) (a b : ℕ → ℂ) (n : ℕ) :
    ch05Q b0 a b n = cfQ a b n := by
  simp only [ch05Q, e552_continuants, cfQ]

private lemma e552_pairNumer (a : ℕ → ℂ) :
    ch05PairNumer a = RNotes.PartI.Chapter05.Entry_5_5_2.bL a := rfl

private lemma e552_pairContract (a : ℕ → ℂ) :
    ch05PairContract a = RNotes.PartI.Chapter05.Entry_5_5_2.βR a := rfl

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter05.ContinuedFractionDefs
theorem solution (a : ℕ → ℂ)  :
    (∀ k : ℕ,
      ch05P 0 (ch05PairNumer a) ((fun _ => 1)) (2 * k + 1) = ch05P 1 (ch05PairContract a) ((fun _ => 1)) k ∧
      ch05Q 0 (ch05PairNumer a) ((fun _ => 1)) (2 * k + 1) = ch05Q 1 (ch05PairContract a) ((fun _ => 1)) k ∧
      (ch05Q 1 (ch05PairContract a) ((fun _ => 1)) k ≠ 0 →
        ch05P 0 (ch05PairNumer a) ((fun _ => 1)) (2 * k + 1) / ch05Q 0 (ch05PairNumer a) ((fun _ => 1)) (2 * k + 1) =
          ch05P 1 (ch05PairContract a) ((fun _ => 1)) k / ch05Q 1 (ch05PairContract a) ((fun _ => 1)) k)) ∧
    ((∀ᶠ k : ℕ in atTop, ch05Q 1 (ch05PairContract a) ((fun _ => 1)) k ≠ 0) → ∀ z : ℂ,
      Tendsto (fun k : ℕ => ch05P 0 (ch05PairNumer a) ((fun _ => 1)) (2 * k + 1) /
        ch05Q 0 (ch05PairNumer a) ((fun _ => 1)) (2 * k + 1)) atTop (𝓝 z) ↔
      Tendsto (fun k : ℕ => ch05P 1 (ch05PairContract a) ((fun _ => 1)) k /
        ch05Q 1 (ch05PairContract a) ((fun _ => 1)) k) atTop (𝓝 z)) := by
  have hpair (k : ℕ) :
      ch05P 0 (ch05PairNumer a) (fun _ => 1) (2*k+1) =
        ch05P 1 (ch05PairContract a) (fun _ => 1) k ∧
      ch05Q 0 (ch05PairNumer a) (fun _ => 1) (2*k+1) =
        ch05Q 1 (ch05PairContract a) (fun _ => 1) k := by
    simpa only [e552_P_zero, e552_P_one, e552_Q,
      e552_pairNumer, e552_pairContract] using
      (RNotes.PartI.Chapter05.Entry_5_5_2.entry_5_5_2 a k)
  have hval (k : ℕ) :
      ch05P 0 (ch05PairNumer a) (fun _ => 1) (2*k+1) /
        ch05Q 0 (ch05PairNumer a) (fun _ => 1) (2*k+1) =
      ch05P 1 (ch05PairContract a) (fun _ => 1) k /
        ch05Q 1 (ch05PairContract a) (fun _ => 1) k := by
    rw [(hpair k).1, (hpair k).2]
  constructor
  · intro k
    exact ⟨(hpair k).1, (hpair k).2, fun _ => hval k⟩
  · intro _ z
    have heq :
        (fun k : ℕ => ch05P 0 (ch05PairNumer a) (fun _ => 1) (2*k+1) /
          ch05Q 0 (ch05PairNumer a) (fun _ => 1) (2*k+1)) =
        (fun k : ℕ => ch05P 1 (ch05PairContract a) (fun _ => 1) k /
          ch05Q 1 (ch05PairContract a) (fun _ => 1) k) :=
      funext hval
    rw [heq]
