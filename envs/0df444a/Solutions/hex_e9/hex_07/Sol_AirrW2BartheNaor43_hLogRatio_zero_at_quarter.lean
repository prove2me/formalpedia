-- Prove2me | solution 1 for AirrW2BartheNaor43.hLogRatio_zero_at_quarter
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-18T18:54:26.356678+00:00
-- url     : https://prove2.me/submissions/9804ca61-defd-46ce-8a6c-ff657e9b3cdf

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

theorem solution : hLogRatio (1 / 4) = 0 := by
  unfold hLogRatio
  have hsin : Real.sin (Real.pi * (1 / 4 : ℝ)) = Real.sqrt 2 / 2 := by
    rw [show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring]
    exact Real.sin_pi_div_four
  rw [hsin]
  have hinner : 2 * (1 / 4 : ℝ) / (Real.sqrt 2 / 2) = (2 : ℝ) ^ (- (1 / 2 : ℝ)) := by
    have h2pos : (0 : ℝ) < 2 := by norm_num
    rw [Real.sqrt_eq_rpow, show 2 * (1 / 4 : ℝ) / ((2 : ℝ) ^ (1 / 2 : ℝ) / 2) = ((2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ by
      field_simp; ring, ← Real.rpow_neg h2pos.le]
  rw [hinner, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  ring
