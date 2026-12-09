-- Prove2me | Theorems.hex_34.hex_e6.Thm_Renaud2019_Parisian_Bridges_discountedTimeMass
-- name    : Renaud2019.Parisian.Bridges.discountedTimeMass
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T01:56:45.369269+00:00
-- url     : https://prove2.me/theorems/34e646f8-5709-57ca-a161-ff65ed68da3f
-- title:
--   Integral discount before a finite or infinite time
-- statement:
--   Integrate the exponential on the finite interval or positive half-line, with infinite time assigned zero terminal discount.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_3a.hex_5a.Thm_Renaud2019_Parisian_Bridges_positiveTimeWindowIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Set Filter AvramDividend.Classical Renaud2019.Parisian
open Kyprianou.Ch08
open scoped NNReal ENNReal Topology
noncomputable section

open scoped Classical in

theorem Renaud2019.Parisian.Bridges.discountedTimeMass (r : ℝ) (hr : 0 < r) (T : ℝ≥0∞) :
    ENNReal.ofReal r *
      (∫⁻ s : ℝ≥0, if (s:ℝ≥0∞) < T then ENNReal.ofReal (Real.exp (-r*(s:ℝ)))
        else 0 ∂positiveTimeLebesgue) = 1 - finiteDiscount r T := by sorry
