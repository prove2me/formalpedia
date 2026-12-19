-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus.integral_sign_change_antitone
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T01:39:47.752959+00:00
-- url     : https://prove2.me/submissions/bbd9c0ea-a398-4dee-951b-039ddcbc2f98

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring

open Set

theorem solution {W h : ℝ → ℝ} {c : ℝ}
    (hc : c ∈ Ioc (0 : ℝ) 1)
    (hleft : ∀ t ∈ Ioo (0 : ℝ) c, 0 ≤ W t)
    (hright : ∀ t ∈ Ioo c (1 : ℝ), W t ≤ 0)
    (hanti : AntitoneOn h (Ioc (0 : ℝ) 1))
    (hW : IntervalIntegrable W MeasureTheory.volume 0 1)
    (hWh : IntervalIntegrable (fun t => W t * h t) MeasureTheory.volume 0 1) :
    h c * (∫ t in (0 : ℝ)..1, W t) ≤ ∫ t in (0 : ℝ)..1, W t * h t := by
  calc
    h c * (∫ t in (0 : ℝ)..1, W t) = ∫ t in (0 : ℝ)..1, W t * h c := by
      rw [intervalIntegral.integral_mul_const]
      ring
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (0 : ℝ) ≤ 1)
        (hW.mul_const (h c)) hWh
      intro t ht
      have ht' : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
      rcases lt_trichotomy t c with hlt | heq | hgt
      · exact mul_le_mul_of_nonneg_left (hanti ht' hc hlt.le) (hleft t ⟨ht.1, hlt⟩)
      · subst t
        exact le_refl _
      · exact mul_le_mul_of_nonpos_left (hanti hc ht' hgt.le) (hright t ⟨hgt, ht.2⟩)
