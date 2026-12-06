-- Prove2me | Theorems.hex_09.hex_df.Thm_ssc_d1_depth_work
-- name    : ssc_d1_depth_work
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:30.614052+00:00
-- url     : https://prove2.me/theorems/09df4d94-7e7e-5284-926c-878e51ffc136
-- title:
--   Geometric decay of the logarithmic work at an active depth
-- statement:
--   With the actual integer phase width and the assumed eightfold decrease of edge count, M/sqrt(u) is at most an explicit constant times s/sqrt(L) times (sqrt(2)/8)^d.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D, time and space bounds. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_d8.hex_0b.Def_SscParameters
import Mathlib.Analysis.Real.Sqrt

theorem ssc_d1_depth_work (s L d M C : ℕ) (large : 0<L)
    (active : 0<Ssc.D1.phaseWidth L d) (shrink : M*8^d≤C*s) :
    (M:ℝ)/Real.sqrt (Ssc.D1.phaseWidth L d) ≤
      Real.sqrt (2*(Ssc.D1.taperDenominator:ℝ)) * C * ((s:ℝ)/Real.sqrt L) *
        (Real.sqrt 2/8)^d := by sorry
