-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus.signedChordMoment_third_nonpos
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T01:43:07.562413+00:00
-- url     : https://prove2.me/submissions/931cd554-3e9c-4024-a16c-db020912e030

import Definitions.hex_ef.hex_e5.Def_HlawkaDiagonal_v1_ChordMoments
import Theorems.hex_a7.hex_4e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_hasDerivAt_signedChordMoment
import Theorems.hex_d8.hex_4a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_signedChordMoment_zero
import Theorems.hex_98.hex_24.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_integral_sign_change_monotone
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
open Set MeasureTheory
private theorem chord_positive {z t : ℝ} (hz : z < 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < 1 - t * z := by
  by_cases ht0 : t = 0
  · simp [ht0]
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  nlinarith [mul_pos htpos (sub_pos.mpr hz), ht.2]
private theorem monotone_chord_domain {f d : ℝ → ℝ}
    (hf : ∀ x ∈ Ico (0 : ℝ) 1, HasDerivAt f (d x) x)
    (hd : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ d x) : MonotoneOn f (Ico (0 : ℝ) 1) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico (0 : ℝ) 1)
  · intro x hx
    exact (hf x hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (hf x (interior_subset hx)).hasDerivWithinAt
  · intro x hx
    exact hd x (interior_subset hx)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus

open Set MeasureTheory HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus

theorem solution {v a z : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hv : (1 / 4 : ℝ) ≤ v)
    (hz0 : 0 ≤ z) (hz1 : z < 1) :
    signedChordMoment v (a - 3) 3 z ≤ 0 := by
  let W : ℝ → ℝ := fun t => (1 - (1 + v) * t) * t ^ 3
  let h : ℝ → ℝ := fun t => (1 - t * z) ^ (a - 3)
  let c : ℝ := 1 / (1 + v)
  have hvp : 0 < 1 + v := by linarith
  have hc : c ∈ Ioc (0 : ℝ) 1 := by
    dsimp only [c]
    constructor
    · positivity
    · exact (div_le_one hvp).mpr (by linarith)
  have hcut : (1 + v) * c = 1 := by dsimp only [c]; field_simp
  have hleft : ∀ t ∈ Ioo (0 : ℝ) c, 0 ≤ W t := by
    intro t ht
    dsimp only [W]
    apply mul_nonneg _ (pow_nonneg ht.1.le 3)
    nlinarith [mul_pos hvp (sub_pos.mpr ht.2)]
  have hright : ∀ t ∈ Ioo c (1 : ℝ), W t ≤ 0 := by
    intro t ht
    dsimp only [W]
    apply mul_nonpos_of_nonpos_of_nonneg _ (pow_nonneg (hc.1.trans ht.1).le 3)
    nlinarith [mul_pos hvp (sub_pos.mpr ht.1)]
  have hmono : MonotoneOn h (Ioc (0 : ℝ) 1) := by
    intro x hx y hy hxy
    dsimp only [h]
    apply Real.rpow_le_rpow_of_nonpos (chord_positive hz1 ⟨hy.1.le, hy.2⟩)
    · nlinarith [mul_nonneg hz0 (sub_nonneg.mpr hxy)]
    · linarith
  have hWc : Continuous W := by dsimp only [W]; fun_prop
  have hbase : Continuous (fun t : ℝ => 1 - t * z) := by fun_prop
  have hhc : ContinuousOn h (Icc (0 : ℝ) 1) :=
    hbase.continuousOn.rpow_const (fun t ht => Or.inl (chord_positive hz1 ht).ne')
  have hW : IntervalIntegrable W volume 0 1 := hWc.intervalIntegrable _ _
  have hWh : IntervalIntegrable (fun t => W t * h t) volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc (by norm_num) (hWc.continuousOn.mul hhc)
  have hmass : (∫ t in (0 : ℝ)..1, W t) = (1 - 4 * v) / 20 := by
    calc
      _ = signedChordMoment v 0 3 0 := by simp [signedChordMoment, W]
      _ = _ := by rw [signedChordMoment_zero]; norm_num; ring
  have hbound := integral_sign_change_monotone hc hleft hright hmono hW hWh
  change (∫ t in (0 : ℝ)..1, W t * h t) ≤ 0
  apply hbound.trans
  rw [hmass]
  apply mul_nonpos_of_nonneg_of_nonpos
  · exact Real.rpow_nonneg (chord_positive hz1 ⟨hc.1.le, hc.2⟩).le (a - 3)
  · linarith
