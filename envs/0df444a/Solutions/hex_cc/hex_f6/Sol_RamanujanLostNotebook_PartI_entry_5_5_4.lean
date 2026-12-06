-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_5_5_4
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:54:44.512394+00:00
-- url     : https://prove2.me/submissions/951dbf3e-a522-448e-8959-045268ab6158

import Definitions.hex_87.hex_04.Def_RamanujanLostNotebook_PartI_ch05_ch05AltDenom
import Definitions.hex_48.hex_c9.Def_RamanujanLostNotebook_PartI_ch05_ch05Continuants
import Definitions.hex_dd.hex_82.Def_RamanujanLostNotebook_PartI_ch05_ch05CubeContract
import Definitions.hex_6d.hex_9f.Def_RamanujanLostNotebook_PartI_ch05_ch05CubeNumer
import Definitions.hex_9f.hex_ac.Def_RamanujanLostNotebook_PartI_ch05_ch05P
import Definitions.hex_d4.hex_91.Def_RamanujanLostNotebook_PartI_ch05_ch05Q
import Definitions.hex_ce.hex_6d.Def_RNotes_PartI_Chapter05_Entry_5_5_4
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_5_5_4`

Title: Odd contraction of the cubic fraction.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5, Entry 5.5.4, p. 142, eq. (5.5.7).
Follows from: `RNotes.PartI.Chapter05.Entry_5_5_4.entry_5_5_4` (odd-part identity), value form `RNotes.PartI.Chapter05.Entry_5_5_4.entry_5_5_4_value`; no statement def (Chapter05 Statements.lean holds only a source-locator list).
Difference: hypothesis IsPrimitiveRoot omega 3 vs rnote ω^2 + ω + 1 = 0; derive it from ω^3 = 1 and ω ≠ 1.
Difference: ch05CubeNumer omega = rnote `Entry_5_5_4.bL ω`, ch05AltDenom a = `Entry_5_5_4.dL a`, ch05CubeContract omega = `Entry_5_5_4.βR ω`, fun j => 1 + a j = `Entry_5_5_4.δR a` (same bodies).
Difference: the side written as 1 + K(...) is ch05P 1 / ch05Q 1 in the node, while rnote writes its numerator as cfQ + cfP and its denominator as cfQ; ch05P 1 = cfQ + cfP follows by linearity of the recurrence in the initial pair (unchecked in Lean).
Difference: continued fractions use the platform ch05P b0 a b / ch05Q b0 a b (continuant pairs with P_(-1)=1, P_0=b0, Q_(-1)=0, Q_0=1) vs rnote `RNotes.PartI.Chapter05.ContinuedFractionDefs.cfP`/`cfQ` (and `P`/`Q` = cfP/cfQ with denominators 1); same recurrence, so ch05P 0 = cfP and ch05Q b0 = cfQ by induction (unchecked in Lean).
Difference: extra conjunct (equivalence of limits of the two approximant sequences when the contracted denominators are eventually nonzero); not in rnote, follows from eventual equality of approximants (value theorem plus Filter.tendsto_congr').
Difference: rnote is stated over any commutative ring (field for the value form); the node is over ℂ.
-/
open Filter Topology
namespace RamanujanLostNotebook.PartI

open RNotes.PartI.Chapter05.ContinuedFractionDefs

/-- Relate both slots of the platform continuant state to the shifted
canonical pair. The leading term acts only on the numerator. -/
lemma entry_5_5_4_continuants_bridge (b0 : ℂ) (b d : ℕ → ℂ) (n : ℕ) :
    ch05Continuants b0 b d n =
      (((gpq b d n).1 + b0 * (gpq b d n).2,
        (gpq b d (n + 1)).1 + b0 * (gpq b d (n + 1)).2),
       ((gpq b d n).2, (gpq b d (n + 1)).2)) := by
  induction n with
  | zero =>
    simp [ch05Continuants, gpq]
  | succ n ih =>
    have hs : gpq b d (n + 2) =
        d (n + 1) • gpq b d (n + 1) + b (n + 1) • gpq b d n := rfl
    simp only [Nat.succ_eq_add_one, ch05Continuants, ih]
    rw [hs]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    congr 2 <;> ring

lemma entry_5_5_4_PQ_bridge (b0 : ℂ) (b d : ℕ → ℂ) (n : ℕ) :
    ch05P b0 b d n = cfP b d n + b0 * cfQ b d n ∧
      ch05Q b0 b d n = cfQ b d n := by
  have h := entry_5_5_4_continuants_bridge b0 b d n
  exact ⟨congrArg (fun t : (ℂ × ℂ) × (ℂ × ℂ) => t.1.2) h,
    congrArg (fun t : (ℂ × ℂ) × (ℂ × ℂ) => t.2.2) h⟩

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter05.ContinuedFractionDefs
theorem solution (a : ℕ → ℂ) (omega : ℂ) (hw : IsPrimitiveRoot omega 3) :
    (∀ k : ℕ,
      ch05P 0 (ch05CubeNumer omega) (ch05AltDenom a) (2 * k + 1) = ch05P 1 (ch05CubeContract omega) ((fun j => 1 + a j)) k ∧
      ch05Q 0 (ch05CubeNumer omega) (ch05AltDenom a) (2 * k + 1) = ch05Q 1 (ch05CubeContract omega) ((fun j => 1 + a j)) k ∧
      (ch05Q 1 (ch05CubeContract omega) ((fun j => 1 + a j)) k ≠ 0 →
        ch05P 0 (ch05CubeNumer omega) (ch05AltDenom a) (2 * k + 1) / ch05Q 0 (ch05CubeNumer omega) (ch05AltDenom a) (2 * k + 1) =
          ch05P 1 (ch05CubeContract omega) ((fun j => 1 + a j)) k / ch05Q 1 (ch05CubeContract omega) ((fun j => 1 + a j)) k)) ∧
    ((∀ᶠ k : ℕ in atTop, ch05Q 1 (ch05CubeContract omega) ((fun j => 1 + a j)) k ≠ 0) → ∀ z : ℂ,
      Tendsto (fun k : ℕ => ch05P 0 (ch05CubeNumer omega) (ch05AltDenom a) (2 * k + 1) /
        ch05Q 0 (ch05CubeNumer omega) (ch05AltDenom a) (2 * k + 1)) atTop (𝓝 z) ↔
      Tendsto (fun k : ℕ => ch05P 1 (ch05CubeContract omega) ((fun j => 1 + a j)) k /
        ch05Q 1 (ch05CubeContract omega) ((fun j => 1 + a j)) k) atTop (𝓝 z)) := by
  have hω : omega ^ 2 + omega + 1 = 0 := by
    have hm : (omega - 1) * (omega ^ 2 + omega + 1) = 0 := by
      calc
        (omega - 1) * (omega ^ 2 + omega + 1) = omega ^ 3 - 1 := by ring
        _ = 0 := by rw [hw.pow_eq_one, sub_self]
    exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr (hw.ne_one (by decide)))
  have hP0 (b d : ℕ → ℂ) (n : ℕ) : ch05P 0 b d n = cfP b d n := by
    rw [(entry_5_5_4_PQ_bridge 0 b d n).1, zero_mul, add_zero]
  have hP1 (b d : ℕ → ℂ) (n : ℕ) :
      ch05P 1 b d n = cfQ b d n + cfP b d n := by
    rw [(entry_5_5_4_PQ_bridge 1 b d n).1, one_mul, add_comm]
  have hQ (b0 : ℂ) (b d : ℕ → ℂ) (n : ℕ) :
      ch05Q b0 b d n = cfQ b d n :=
    (entry_5_5_4_PQ_bridge b0 b d n).2
  have hEq (k : ℕ) :
      ch05P 0 (ch05CubeNumer omega) (ch05AltDenom a) (2 * k + 1) =
        ch05P 1 (ch05CubeContract omega) (fun j => 1 + a j) k ∧
      ch05Q 0 (ch05CubeNumer omega) (ch05AltDenom a) (2 * k + 1) =
        ch05Q 1 (ch05CubeContract omega) (fun j => 1 + a j) k := by
    simp only [hP0, hP1, hQ]
    exact RNotes.PartI.Chapter05.Entry_5_5_4.entry_5_5_4 omega hω a k
  have hquot (k : ℕ) :
      ch05P 0 (ch05CubeNumer omega) (ch05AltDenom a) (2 * k + 1) /
        ch05Q 0 (ch05CubeNumer omega) (ch05AltDenom a) (2 * k + 1) =
      ch05P 1 (ch05CubeContract omega) (fun j => 1 + a j) k /
        ch05Q 1 (ch05CubeContract omega) (fun j => 1 + a j) k := by
    rw [(hEq k).1, (hEq k).2]
  refine ⟨?_, ?_⟩
  · intro k
    exact ⟨(hEq k).1, (hEq k).2, fun _ => hquot k⟩
  · intro _ z
    have he :
        (fun k : ℕ => ch05P 0 (ch05CubeNumer omega) (ch05AltDenom a) (2 * k + 1) /
          ch05Q 0 (ch05CubeNumer omega) (ch05AltDenom a) (2 * k + 1)) =
        (fun k : ℕ => ch05P 1 (ch05CubeContract omega) (fun j => 1 + a j) k /
          ch05Q 1 (ch05CubeContract omega) (fun j => 1 + a j) k) :=
      funext hquot
    rw [he]
