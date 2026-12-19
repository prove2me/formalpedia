-- Prove2me | solution 1 for AirrW2BartheNaor43.crossover_exact_at_4_over_3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-18T18:54:25.440528+00:00
-- url     : https://prove2.me/submissions/f0d13db9-a28b-4d80-a279-d92f9da5ea19

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Definitions.hex_5f.hex_bb.Def_AirrW2BartheNaor43

open Real Finset MeasureTheory
open AirrW2BartheNaor43

theorem solution :
    diagBranch (4 / 3) = (2 : ℝ) ^ (- (1 / 4 : ℝ)) ∧
    gaussBranch (4 / 3) = (2 : ℝ) ^ (- (1 / 4 : ℝ)) := by
  constructor
  · unfold diagBranch; norm_num
  · unfold gaussBranch
    have h1 : (1 : ℝ) - 1 / (4 / 3 : ℝ) = 1 / 4 := by norm_num
    rw [h1]
    have hsin : Real.sin (Real.pi * (1 / 4 : ℝ)) = Real.sqrt 2 / 2 := by
      rw [show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring]
      exact Real.sin_pi_div_four
    rw [hsin]
    have hinner : 2 * (1 / 4 : ℝ) / (Real.sqrt 2 / 2) = 1 / Real.sqrt 2 := by
      field_simp
      ring
    rw [hinner]
    have h2pos : (0 : ℝ) < 2 := by norm_num
    rw [Real.sqrt_eq_rpow, one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg h2pos.le,
        ← Real.rpow_mul h2pos.le]
    norm_num
