-- Prove2me | solution 1 for Mata2024.Bridges.weakBelowShiftAfterDelay
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:53:40.85949+00:00
-- url     : https://prove2.me/submissions/2c2a25ac-8e74-48ce-91a1-8cb0779309e2

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Mata2024
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (Y Z : ℝ≥0 → ℝ) (s : ℝ≥0) (a : ℝ)
    (hBefore : ∀ t < s, a < Y t) (hAfter : ∀ u, Y (s+u) = Z u) :
    let U : ℝ≥0∞ := Mata2024.weakBelow (fun t (_ : Unit) => Y t) a ()
    let V : ℝ≥0∞ := Mata2024.weakBelow (fun t (_ : Unit) => Z t) a ()
    U = (s:ℝ≥0∞)+V := by
  let A (p : ℝ≥0 → ℝ) :=
    {t : ℝ≥0∞ | ∃ u : ℝ≥0, p u ≤ a ∧ t = (u:ℝ≥0∞)}
  have hImage : A Y = (fun t : ℝ≥0∞ => (s:ℝ≥0∞)+t) '' A Z := by
    ext t
    change (∃ u : ℝ≥0, Y u ≤ a ∧ t = (u:ℝ≥0∞)) ↔
      ∃ r : ℝ≥0∞, (∃ u : ℝ≥0, Z u ≤ a ∧ r = (u:ℝ≥0∞)) ∧ (s:ℝ≥0∞)+r = t
    constructor
    · rintro ⟨v,hY,rfl⟩
      have hl : s ≤ v := le_of_not_gt (fun hh => hY.not_gt (hBefore v hh))
      have hv : s+(v-s) = v := add_tsub_cancel_of_le hl
      have hZ : Z (v-s) ≤ a := by rw [← hAfter,hv]; exact hY
      exact ⟨(v-s:ℝ≥0),⟨v-s,hZ,rfl⟩,by rw [← ENNReal.coe_add,hv]⟩
    · rintro ⟨_,⟨u,hZ,rfl⟩,rfl⟩
      refine ⟨s+u,?_,by rw [ENNReal.coe_add]⟩
      rwa [hAfter]
  change sInf (A Y) = (s:ℝ≥0∞)+sInf (A Z)
  rw [hImage,ENNReal.add_sInf,sInf_image]
