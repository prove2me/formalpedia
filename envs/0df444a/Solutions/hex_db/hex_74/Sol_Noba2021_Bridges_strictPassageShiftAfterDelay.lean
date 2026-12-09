-- Prove2me | solution 1 for Noba2021.Bridges.strictPassageShiftAfterDelay
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:31:58.997649+00:00
-- url     : https://prove2.me/submissions/8965804c-2d81-4a11-b973-2ff63278ad98

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (Y Z : ℝ≥0 → ℝ) (s : ℝ≥0) (a : ℝ)
    (hBefore : ∀ t ≤ s, Y t ≤ a) (hAfter : ∀ u, Y (s+u) = Z u) :
    let U : ℝ≥0∞ := firstAbove (fun t (_ : Unit) => Y t) a ()
    let V : ℝ≥0∞ := firstAbove (fun t (_ : Unit) => Z t) a ()
    U = (s:ℝ≥0∞)+V := by
  let A (p : ℝ≥0 → ℝ) :=
    {t : ℝ≥0∞ | ∃ u : ℝ≥0, 0 < u ∧ a < p u ∧ t = (u:ℝ≥0∞)}
  have hImage : A Y = (fun t : ℝ≥0∞ => (s:ℝ≥0∞)+t) '' A Z := by
    ext t
    change (∃ u : ℝ≥0, 0 < u ∧ a < Y u ∧ t = (u:ℝ≥0∞)) ↔
      ∃ r : ℝ≥0∞, (∃ u : ℝ≥0, 0 < u ∧ a < Z u ∧ r = (u:ℝ≥0∞)) ∧ (s:ℝ≥0∞)+r = t
    constructor
    · rintro ⟨v,hv,hY,rfl⟩
      have hlt : s < v := lt_of_not_ge (fun hh => hY.not_ge (hBefore v hh))
      have ht : 0 < v-s := tsub_pos_of_lt hlt
      have hv' : s+(v-s) = v := add_tsub_cancel_of_le hlt.le
      have hZ : a < Z (v-s) := by rw [← hAfter,hv']; exact hY
      exact ⟨(v-s:ℝ≥0),⟨v-s,ht,hZ,rfl⟩,by rw [← ENNReal.coe_add,hv']⟩
    · rintro ⟨_,⟨u,hu,hZ,rfl⟩,rfl⟩
      refine ⟨s+u,add_pos_of_nonneg_of_pos (show 0 ≤ s from bot_le) hu,?_,by rw [ENNReal.coe_add]⟩
      rwa [hAfter]
  change sInf (A Y) = (s:ℝ≥0∞)+sInf (A Z)
  rw [hImage,ENNReal.add_sInf,sInf_image]
