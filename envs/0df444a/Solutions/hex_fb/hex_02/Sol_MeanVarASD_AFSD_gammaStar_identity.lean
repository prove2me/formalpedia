-- Prove2me | solution 1 for MeanVarASD.AFSD.gammaStar_identity
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T11:15:17.669338+00:00
-- url     : https://prove2.me/submissions/b3940bb5-d044-40a5-b0ed-7929eff0753b

import Mathlib
import Definitions.hex_d9.hex_63.Def_MeanVarASD_AFSD_Defs

open MeanVarASD.AFSD

theorem solution (t : ℝ) :
    fAux (-t) / (2 * t + fAux (-t)) = (-t + Real.sqrt (1 + t ^ 2)) / (t + Real.sqrt (1 + t ^ 2)) ∧
      (-t + Real.sqrt (1 + t ^ 2)) / (t + Real.sqrt (1 + t ^ 2)) = gammaStar t := by
  have hs : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hpos : 0 < t + Real.sqrt (1 + t ^ 2) := by
    nlinarith [Real.sqrt_nonneg (1 + t ^ 2), sq_nonneg (t + Real.sqrt (1 + t ^ 2))]
  refine ⟨?_, ?_⟩
  · unfold fAux
    congr 1
    · ring_nf
    · ring_nf
  · unfold gammaStar
    rw [add_comm (t ^ 2) 1]
    have hden : 0 < 1 + 2 * t * (t + Real.sqrt (1 + t ^ 2)) := by nlinarith
    rw [div_eq_div_iff hpos.ne' hden.ne']
    linear_combination (2 * t) * hs
