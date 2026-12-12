-- Prove2me | solution 1 for HypercubeBirkhoffGapV3.hypercube_L1_unique_uniform_attainment
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:33:17.476653+00:00
-- url     : https://prove2.me/submissions/614e7001-e80e-47da-a87b-9aa6908cd2df

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ
import Theorems.hex_75.hex_a9.Thm_HypercubeBirkhoffGapV3_sq_nonneg

open HypercubeBirkhoffGapV3

theorem solution (w0 w1 a b : Int)
    (hw0 : 0 < w0) (hw1 : 0 < w1) (ha : 0 < a) (hb : 0 < b) :
    let tr := (w0 + w1) * a
    let det := w0 * w1 * (a * a - b * b)
    let disc := tr * tr - 4 * det
    a * a * disc - b * b * (tr * tr) = a * a * (a * a - b * b) * ((w0 - w1) * (w0 - w1)) ∧
    0 < tr ∧
    (b < a → 0 < det ∧ b * b * (tr * tr) ≤ a * a * disc ∧ (b * b * (tr * tr) = a * a * disc ↔ w0 = w1)) ∧
    (a < b → det < 0 ∧ a * a * disc ≤ b * b * (tr * tr) ∧ (a * a * disc = b * b * (tr * tr) ↔ w0 = w1)) := by
  intro tr det disc
  have hid : a * a * disc - b * b * (tr * tr) = a * a * (a * a - b * b) * ((w0 - w1) * (w0 - w1)) := by
    dsimp only [disc, tr, det]; grind
  have htr : 0 < tr := Int.mul_pos (by omega) ha
  have hw01 : 0 < w0 * w1 := Int.mul_pos hw0 hw1
  have ha2 : 0 < a * a := Int.mul_pos ha ha
  have hsq : 0 ≤ (w0 - w1) * (w0 - w1) := sq_nonneg (w0 - w1)
  have hsq0 : (w0 - w1) * (w0 - w1) = 0 ↔ w0 = w1 := by
    constructor
    · intro h0
      by_cases h : w0 = w1
      · exact h
      · have hpos : 0 < (w0 - w1) * (w0 - w1) := by
          by_cases hp : 0 < w0 - w1
          · exact Int.mul_pos hp hp
          · have hn := Int.mul_pos (by omega : 0 < -(w0 - w1)) (by omega : 0 < -(w0 - w1))
            have : (-(w0 - w1)) * (-(w0 - w1)) = (w0 - w1) * (w0 - w1) := by grind
            omega
        omega
    · intro h; subst h; grind
  refine ⟨hid, htr, ?_, ?_⟩
  · intro hba
    have hd : 0 < a * a - b * b := by
      have hm := Int.mul_pos (by omega : 0 < a - b) (by omega : 0 < a + b)
      have hf : a * a - b * b = (a - b) * (a + b) := by grind
      omega
    have hcoeff : 0 < a * a * (a * a - b * b) := Int.mul_pos ha2 hd
    have hnn := Int.mul_nonneg (by omega : 0 ≤ a * a * (a * a - b * b)) hsq
    refine ⟨Int.mul_pos hw01 hd, by omega, ?_⟩
    constructor
    · intro heq
      have hmul0 : a * a * (a * a - b * b) * ((w0 - w1) * (w0 - w1)) = 0 := by omega
      cases Int.mul_eq_zero.mp hmul0 with
      | inl hc => omega
      | inr hs => exact hsq0.mp hs
    · intro h; subst h; omega
  · intro hab
    have hd : 0 < b * b - a * a := by
      have hm := Int.mul_pos (by omega : 0 < b - a) (by omega : 0 < b + a)
      have hf : b * b - a * a = (b - a) * (b + a) := by grind
      omega
    have hdet_neg : det < 0 := by
      dsimp only [det]
      have hm := Int.mul_pos hw01 hd
      have hf : w0 * w1 * (a * a - b * b) = -(w0 * w1 * (b * b - a * a)) := by grind
      omega
    have hcoeff : 0 < a * a * (b * b - a * a) := Int.mul_pos ha2 hd
    have hnn := Int.mul_nonneg (by omega : 0 ≤ a * a * (b * b - a * a)) hsq
    have hflip : b * b * (tr * tr) - a * a * disc = a * a * (b * b - a * a) * ((w0 - w1) * (w0 - w1)) := by grind
    refine ⟨hdet_neg, by omega, ?_⟩
    constructor
    · intro heq
      have hmul0 : a * a * (b * b - a * a) * ((w0 - w1) * (w0 - w1)) = 0 := by omega
      cases Int.mul_eq_zero.mp hmul0 with
      | inl hc => omega
      | inr hs => exact hsq0.mp hs
    · intro h; subst h; omega
