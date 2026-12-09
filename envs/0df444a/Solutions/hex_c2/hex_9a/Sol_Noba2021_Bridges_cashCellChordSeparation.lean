-- Prove2me | solution 1 for Noba2021.Bridges.cashCellChordSeparation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:26:12.992756+00:00
-- url     : https://prove2.me/submissions/7d96a2c2-1735-421c-99f9-c1cee67fdc30

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_ef.hex_24.Thm_Noba2021_Bridges_controlSlopeConsequences
import Mathlib
open Noba2021
set_option autoImplicit false

theorem solution (w : ℝ → ℝ) (β : ℝ) (hβ : 1≤β) (hw : Slopes w β)
    (y l r : ℝ) (hl : 0≤l) (hr : 0≤r) :
    let a := 1-(w (y+l-r)-w (y-r))/l
    let b := (w y-w (y-r))/r-β
    w y-w (y+l-r)+l-β*r=l*a+r*b ∧
      (l>0 → |a|≤1+β) ∧ (r>0 → |b|≤2*β) := by
  dsimp only
  have hb : 0≤β := zero_le_one.trans hβ
  have H := (Noba2021.Bridges.controlSlopeConsequences w β hb hw).1
  have hL : |w (y+l-r)-w (y-r)|≤β*l := by
    simpa [show y+l-r-(y-r)=l by ring,abs_of_nonneg hl] using H (y+l-r) (y-r)
  have hR : |w y-w (y-r)|≤β*r := by
    simpa [show y-(y-r)=r by ring,abs_of_nonneg hr] using H y (y-r)
  refine ⟨?_,?_,?_⟩
  · rcases hl.eq_or_lt with h|h <;> rcases hr.eq_or_lt with h'|h'
    · simp [← h,← h']
    · simp [← h]; field_simp [h'.ne'] <;> ring
    · simp [← h']; field_simp [h.ne'] <;> ring
    · field_simp [h.ne',h'.ne'] <;> ring
  · intro hn
    have hu : |(w (y+l-r)-w (y-r))/l|≤β := by
      rw [abs_div,abs_of_pos hn]; exact (div_le_iff₀ hn).mpr hL
    exact (abs_sub ..).trans (by rw [abs_one]; linarith)
  · intro hn
    have hu : |(w y-w (y-r))/r|≤β := by
      rw [abs_div,abs_of_pos hn]; exact (div_le_iff₀ hn).mpr hR
    exact (abs_sub ..).trans (by rw [abs_of_nonneg hb]; linarith)
