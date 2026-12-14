-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_17_4_6
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T19:05:05.343711+00:00
-- url     : https://prove2.me/submissions/a6f075b8-5a2c-4af2-8869-8fc9093d1880

import Definitions.hex_a2.hex_5e.Def_RamanujanLostNotebook_PartI_ch17_ch17Degree
import Definitions.hex_51.hex_21.Def_RamanujanLostNotebook_PartI_ch17_ch17K
import Definitions.hex_16.hex_4c.Def_RNotes_PartI_Chapter17_Entry_17_4_6
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_17_4_6`

Title: Degree-119 elliptic modular identity.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17, Entry 17.4.6, p. 393.
Follows from: `RNotes.PartI.Chapter17.Entry_17_4_6.entry_17_4_6`. Proves statement def `RNotes.PartI.Chapter17.e17406` of Statements.lean (degree 119, (P^2-Q)^2 = Q*R^(1/3)*(P-R^(1/3))); P, Q, R, S match the node term by term. Confidence high.
Difference: degree hypothesis: the node assumes ch17Degree n a b, i.e. n * ch17K (1 - a) / ch17K a = ch17K (1 - b) / ch17K b, with separate bounds 0 < a < 1, 0 < b < 1; rnote's hypothesis is Degree n a b = (0 < a < 1, 0 < b < 1, nome b = nome a ^ n) with nome a = exp (-pi * K (1 - a) / K a). ch17K and rnote's K are the same integral; the two conditions are equivalent by injectivity of Real.exp and exp x ^ n = exp (n * x) (unchecked in Lean).
Difference: notation: rnote's P a b = 1 - A a b - B a b, Q a b = S a b - A a b - B a b + C a b, R a b = 4 * C a b with A, B, C the eighth roots rp (a*b) (1/8), rp ((1-a)*(1-b)) (1/8), rp (a*b*(1-a)*(1-b)) (1/8); the node's let-bound A, B, C are the radicands (C = A*B) and P, Q, R are spelled out the same way with Real.rpow _ (1/8).
Difference: the node's unused multiplier m = K a / K b is not part of the conclusion; rnote's e17406 has no multiplier either.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hdegree : ch17Degree 119 a b) :
    let A : ℝ := a * b;
    let B : ℝ := (1 - a) * (1 - b);
    let C : ℝ := A * B;
    let S : ℝ := Real.sqrt ((1 + Real.sqrt A + Real.sqrt B) / 2);
    let P : ℝ := 1 - Real.rpow A (1 / 8 : ℝ) - Real.rpow B (1 / 8 : ℝ);
    let Q : ℝ := S - Real.rpow A (1 / 8 : ℝ) - Real.rpow B (1 / 8 : ℝ) + Real.rpow C (1 / 8 : ℝ);
    let R : ℝ := 4 * Real.rpow C (1 / 8 : ℝ);
    (((P ^ 2) - Q) ^ 2) = ((Q * (Real.rpow R (1 / 3 : ℝ))) * (P - (Real.rpow R (1 / 3 : ℝ)))) := by
  have hratio : (119 : ℝ) * (RNotes.PartI.Chapter17.K (1 - a) /
      RNotes.PartI.Chapter17.K a) =
      RNotes.PartI.Chapter17.K (1 - b) / RNotes.PartI.Chapter17.K b := by
    change ((119 : ℕ) : ℝ) * RNotes.PartI.Chapter17.K (1 - a) /
      RNotes.PartI.Chapter17.K a =
      RNotes.PartI.Chapter17.K (1 - b) / RNotes.PartI.Chapter17.K b at hdegree
    simpa only [Nat.cast_ofNat, mul_div_assoc] using hdegree
  have hnome : RNotes.PartI.Chapter17.nome b =
      RNotes.PartI.Chapter17.nome a ^ (119 : ℕ) := by
    unfold RNotes.PartI.Chapter17.nome
    rw [← Real.exp_nat_mul]
    apply congrArg Real.exp
    simp only [Nat.cast_ofNat, mul_div_assoc]
    rw [← hratio]
    ring
  have hdeg : RNotes.PartI.Chapter17.Degree 119 a b :=
    ⟨ha0, ha1, hb0, hb1, hnome⟩
  have h := RNotes.PartI.Chapter17.Entry_17_4_6.entry_17_4_6 a b
  unfold RNotes.PartI.Chapter17.e17406 at h
  have he := h hdeg
  unfold RNotes.PartI.Chapter17.P RNotes.PartI.Chapter17.Q
    RNotes.PartI.Chapter17.R RNotes.PartI.Chapter17.A
    RNotes.PartI.Chapter17.B RNotes.PartI.Chapter17.C
    RNotes.PartI.Chapter17.S RNotes.PartI.Chapter17.rp at he
  rw [show a * b * (1 - a) * (1 - b) =
      (a * b) * ((1 - a) * (1 - b)) by ring] at he
  exact he
