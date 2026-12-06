-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_17_3_3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-04T22:15:58.035041+00:00
-- url     : https://prove2.me/submissions/27ac47e1-04a7-4b11-98a3-a5e4f3fc5cd2

import Definitions.hex_a2.hex_5e.Def_RamanujanLostNotebook_PartI_ch17_ch17Degree
import Definitions.hex_51.hex_21.Def_RamanujanLostNotebook_PartI_ch17_ch17K
import Definitions.hex_8b.hex_be.Def_RNotes_PartI_Chapter17_Entry_17_3_3
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_17_3_3`

Title: Corrected degree-8 elliptic modular identity.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17, Entry 17.3.3, p. 385.
Follows from: theorem `RNotes.PartI.Chapter17.Entry_17_3_3.entry_17_3_3` (module `RNotes.PartI.Chapter17.Entry_17_3_3`), which proves statement `RNotes.PartI.Chapter17.e17303` of `RNotes.PartI.Chapter17.Statements` for all real parameters.
Difference: degree hypothesis. The node assumes ch17Degree n a b, i.e. n * ch17K (1 - a) / ch17K a = ch17K (1 - b) / ch17K b, with separate bounds 0 < a < 1, 0 < b < 1; rnote's hypothesis is Degree n a b = (0 < a < 1, 0 < b < 1, nome b = nome a ^ n) with nome a = exp (-pi * K (1 - a) / K a). ch17K and rnote's K are the same integral; the two conditions are equivalent by injectivity of Real.exp and exp x ^ n = exp (n * x) (unchecked in Lean).
Difference: constant form. rnote's right side is 2 * rp (16*b*(1-a)) (1/8); the node writes (2 * Real.sqrt 2) * Real.rpow (b*(1-a)) (1/8). Equal since 16^(1/8) = sqrt 2 and rpow is multiplicative on nonnegative arguments.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hdegree : ch17Degree 8 a b) :
    ((1 - Real.rpow (1 - a) (1 / 4 : ℝ)) *
      (1 - Real.rpow b (1 / 4 : ℝ))) =
      ((2 * Real.sqrt 2) * Real.rpow (b * (1 - a)) (1 / 8 : ℝ)) := by
  have hK (x : ℝ) : ch17K x = RNotes.PartI.Chapter17.K x := rfl
  have hratio :
      (8 : ℝ) * (RNotes.PartI.Chapter17.K (1 - a) /
        RNotes.PartI.Chapter17.K a) =
      RNotes.PartI.Chapter17.K (1 - b) / RNotes.PartI.Chapter17.K b := by
    simpa only [ch17Degree, hK, Nat.cast_ofNat, mul_div_assoc] using hdegree
  have hd : RNotes.PartI.Chapter17.Degree 8 a b := by
    refine ⟨ha0, ha1, hb0, hb1, ?_⟩
    unfold RNotes.PartI.Chapter17.nome
    rw [← Real.exp_nat_mul]
    apply congrArg Real.exp
    simp only [Nat.cast_ofNat, mul_div_assoc, ← hratio] <;> ring
  have h := RNotes.PartI.Chapter17.Entry_17_3_3.entry_17_3_3 a b
  unfold RNotes.PartI.Chapter17.e17303 at h
  have hh := h hd
  unfold RNotes.PartI.Chapter17.rp at hh
  have h16 : (16 : ℝ) ^ (1 / 8 : ℝ) = Real.sqrt 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num,
      ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2) 4 (1 / 8 : ℝ),
      show ((4 : ℕ) : ℝ) * (1 / 8 : ℝ) = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow]
  rw [hh, show (16 : ℝ) * b * (1 - a) = 16 * (b * (1 - a)) by ring]
  simp only [Real.rpow_eq_pow]
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 16)
    (mul_nonneg hb0.le (sub_nonneg.mpr ha1.le)), h16] <;> ring
