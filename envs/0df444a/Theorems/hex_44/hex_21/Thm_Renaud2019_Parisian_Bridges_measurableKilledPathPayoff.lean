-- Prove2me | Theorems.hex_44.hex_21.Thm_Renaud2019_Parisian_Bridges_measurableKilledPathPayoff
-- name    : Renaud2019.Parisian.Bridges.measurableKilledPathPayoff
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T01:34:32.05819+00:00
-- url     : https://prove2.me/theorems/4421e08f-ac46-5a1c-a5ce-db9f7c65a500
-- title:
--   Measurable Parisian payoff on coordinate paths
-- statement:
--   Use the dyadic strict-passage clock and measurable dyadic evaluation to integrate the actual negative occupation on all right-continuous paths.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_c5.hex_b8.Thm_Renaud2019_Parisian_Bridges_measurablePathEvaluation
import Theorems.hex_ef.hex_a4.Thm_Renaud2019_Parisian_Bridges_dyadicStrictPassage
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

open scoped Classical in

theorem Renaud2019.Parisian.Bridges.measurableKilledPathPayoff (p q a : ℝ) :
    ∃ G : ℝ × (ℝ≥0 → ℝ) → ℝ≥0∞, Measurable G ∧
      ∀ x : ℝ, ∀ f : ℝ≥0 → ℝ, (∀ t, ContinuousWithinAt f (Ici t) t) →
        let T : ℝ≥0∞ := ⨅ (t : ℝ≥0) (_ : a < x+f t), (t : ℝ≥0∞)
        G (x,f) = if T = ⊤ then 0 else
          ENNReal.ofReal (Real.exp (-q*T.toReal-p*(volume
            {s : ℝ | 0 < s ∧ s ≤ T.toReal ∧ x+f s.toNNReal < 0}).toReal)) := by sorry
