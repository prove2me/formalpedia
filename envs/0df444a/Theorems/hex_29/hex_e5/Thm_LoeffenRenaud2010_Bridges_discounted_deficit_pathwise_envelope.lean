-- Prove2me | Theorems.hex_29.hex_e5.Thm_LoeffenRenaud2010_Bridges_discounted_deficit_pathwise_envelope
-- name    : LoeffenRenaud2010.Bridges.discounted_deficit_pathwise_envelope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T09:23:24.359294+00:00
-- url     : https://prove2.me/theorems/29e568ff-cec0-518f-9ab7-e39b3ffdf3ea
-- title:
--   A single causing jump controls the discounted deficit
-- statement:
--   For a jump of magnitude at least one, use its atom in the discounted jump sum. Otherwise bound the deficit by one. Preserve half the discount for the large-capital limit.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.Linarith

open MeasureTheory Set
open scoped ENNReal NNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.discounted_deficit_pathwise_envelope (J : ℝ≥0 → ℝ) (hJ : Measurable J)
    (a : ℝ) (ha : 0 ≤ a) (t : ℝ≥0) (ht : 0 < t)
    (d : ℝ) (hd : 0 ≤ d) (hdJ : d ≤ -J t)
    (B : ℝ≥0∞)
    (hB : B = ∫⁻ p, ((Iic (-1 : ℝ)).indicator (fun z => ENNReal.ofReal (-z)) p.2) *
        ENNReal.ofReal (Real.exp (-a * (p.1 : ℝ)))
      ∂((Measure.count.restrict {s : ℝ≥0 | 0 < s ∧ J s ≠ 0}).map (fun s => (s,J s))))
    (hfin : B ≠ ⊤) :
    Real.exp (-(2*a) * (t : ℝ)) * d ≤
      Real.exp (-a * (t : ℝ)) * (1+B.toReal) := by
  sorry
