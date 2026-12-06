-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_5_5_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:54:30.874657+00:00
-- url     : https://prove2.me/submissions/31eb7b74-baef-4390-9232-d7e80c81889a

import Definitions.hex_48.hex_c9.Def_RamanujanLostNotebook_PartI_ch05_ch05Continuants
import Definitions.hex_9f.hex_ac.Def_RamanujanLostNotebook_PartI_ch05_ch05P
import Definitions.hex_da.hex_da.Def_RamanujanLostNotebook_PartI_ch05_ch05PairNumer
import Definitions.hex_d4.hex_91.Def_RamanujanLostNotebook_PartI_ch05_ch05Q
import Definitions.hex_af.hex_37.Def_RNotes_PartI_Chapter05_Entry_5_5_1
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_5_5_1`

Title: Finite contraction with quadratic q powers.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5, Entry 5.5.1, p. 140, eq. (5.5.1).
Follows from: `RNotes.PartI.Chapter05.Entry_5_5_1.entry_5_5_1` (numerator and denominator identity), value form `RNotes.PartI.Chapter05.Entry_5_5_1.entry_5_5_1_value`; no statement def (Chapter05 Statements.lean holds only a source-locator list).
Difference: leftNumer is rnote `Entry_5_5_1.βL a q` (same body); ch05PairNumer (fun j => a * q^(2j-1)) equals `Entry_5_5_1.bR a q` pointwise after a parity case split (q^(2(k/2)-1) = q^(k-1) for even k, q^(k-2) for odd k ≥ 3; unchecked in Lean).
Difference: the side written as 1 + K(...) is ch05P 1 / ch05Q 1 in the node, while rnote writes its numerator as cfQ + cfP and its denominator as cfQ; ch05P 1 = cfQ + cfP follows by linearity of the recurrence in the initial pair (unchecked in Lean).
Difference: continued fractions use the platform ch05P b0 a b / ch05Q b0 a b (continuant pairs with P_(-1)=1, P_0=b0, Q_(-1)=0, Q_0=1) vs rnote `RNotes.PartI.Chapter05.ContinuedFractionDefs.cfP`/`cfQ` (and `P`/`Q` = cfP/cfQ with denominators 1); same recurrence, so ch05P 0 = cfP and ch05Q b0 = cfQ by induction (unchecked in Lean).
Difference: the node's third conjunct is the quotient form P_left/Q_left = P_right/Q_right; rnote's value theorem states 1 + P/Q; it follows from the first two conjuncts directly.
Difference: rnote is stated over any commutative ring (field for the value form); the node is over ℂ.
-/
open Filter Topology
namespace RamanujanLostNotebook.PartI

open RNotes.PartI.Chapter05.ContinuedFractionDefs

private theorem e551_cont_bridge (c : ℂ) (a b : ℕ → ℂ) (n : ℕ) :
    ch05Continuants c a b n =
      (((gpq a b n).1 + c * (gpq a b n).2,
        (gpq a b (n + 1)).1 + c * (gpq a b (n + 1)).2),
       ((gpq a b n).2, (gpq a b (n + 1)).2)) := by
  induction n with
  | zero =>
      simp [ch05Continuants, gpq]
  | succ n ih =>
      simp only [ch05Continuants, ih]
      rw [show gpq a b (n + 1 + 1) =
        b (n + 1) • gpq a b (n + 1) + a (n + 1) • gpq a b n from rfl]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      congr 2 <;> ring

private theorem e551_P_bridge (c : ℂ) (a b : ℕ → ℂ) (n : ℕ) :
    ch05P c a b n = cfP a b n + c * cfQ a b n := by
  simp only [ch05P, e551_cont_bridge, cfP, cfQ]

private theorem e551_Q_bridge (c : ℂ) (a b : ℕ → ℂ) (n : ℕ) :
    ch05Q c a b n = cfQ a b n := by
  simp only [ch05Q, e551_cont_bridge, cfQ]

private theorem e551_pair_bridge (a q : ℂ) :
    ch05PairNumer (fun j => a * q ^ (2 * j - 1)) =
      RNotes.PartI.Chapter05.Entry_5_5_1.bR a q := by
  funext k
  unfold ch05PairNumer RNotes.PartI.Chapter05.Entry_5_5_1.bR
  by_cases hk : k ≤ 1
  · simp only [if_pos hk]
  · simp only [if_neg hk]
    by_cases he : k % 2 = 0
    · have h : 2 * (k / 2) - 1 = k - 1 := by omega
      simp only [if_pos he, h]
    · have h : 2 * (k / 2) - 1 = k - 2 := by omega
      simp only [if_neg he, h]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter05.ContinuedFractionDefs
theorem solution (a q : ℂ) (n : ℕ) (hn : 0 < n) :
    let leftNumer : ℕ → ℂ := fun j => if j ≤ 1 then a * q else a ^ 2 * q ^ (4 * (j - 1))
    let rightNumer := ch05PairNumer (fun j => a * q ^ (2 * j - 1))
    ch05P 1 leftNumer (fun _ => 1) n = ch05P 0 rightNumer (fun _ => 1) (2 * n + 1) ∧
    ch05Q 1 leftNumer (fun _ => 1) n = ch05Q 0 rightNumer (fun _ => 1) (2 * n + 1) ∧
    (ch05Q 1 leftNumer (fun _ => 1) n ≠ 0 →
      ch05P 1 leftNumer (fun _ => 1) n / ch05Q 1 leftNumer (fun _ => 1) n =
        ch05P 0 rightNumer (fun _ => 1) (2 * n + 1) /
          ch05Q 0 rightNumer (fun _ => 1) (2 * n + 1)) := by
  obtain ⟨hp, hq⟩ :=
    RNotes.PartI.Chapter05.Entry_5_5_1.entry_5_5_1 a q n hn
  have hp' :
      ch05P 1 (RNotes.PartI.Chapter05.Entry_5_5_1.βL a q) (fun _ => 1) n =
        ch05P 0 (RNotes.PartI.Chapter05.Entry_5_5_1.bR a q) (fun _ => 1) (2 * n + 1) := by
    simp only [e551_P_bridge, one_mul, zero_mul, add_zero]
    exact (add_comm _ _).trans hp.symm
  have hq' :
      ch05Q 1 (RNotes.PartI.Chapter05.Entry_5_5_1.βL a q) (fun _ => 1) n =
        ch05Q 0 (RNotes.PartI.Chapter05.Entry_5_5_1.bR a q) (fun _ => 1) (2 * n + 1) := by
    simpa only [e551_Q_bridge] using hq.symm
  dsimp only
  rw [e551_pair_bridge a q]
  exact ⟨hp', hq', fun _ => congrArg₂ (fun x y : ℂ => x / y) hp' hq'⟩
