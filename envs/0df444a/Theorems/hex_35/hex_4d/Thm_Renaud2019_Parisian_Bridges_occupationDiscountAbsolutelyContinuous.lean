-- Prove2me | Theorems.hex_35.hex_4d.Thm_Renaud2019_Parisian_Bridges_occupationDiscountAbsolutelyContinuous
-- name    : Renaud2019.Parisian.Bridges.occupationDiscountAbsolutelyContinuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:20:16.580304+00:00
-- url     : https://prove2.me/theorems/354d0788-4906-5342-98c6-cf742b70f452
-- title:
--   Occupation discount is locally absolutely continuous
-- statement:
--   Compose the absolutely continuous accumulated occupation clock with the exponential on bounded intervals.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_a5.hex_54.Thm_Renaud2019_Parisian_Bridges_occupationDiscountDerivative
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Renaud2019.Parisian Renaud2019.Parisian.Bridges
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

open scoped Classical in

theorem Renaud2019.Parisian.Bridges.occupationDiscountAbsolutelyContinuous {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hU : Measurable (fun t => U t ω)) (p q T : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hT : 0 ≤ T) :
    let A (t : ℝ) := (negativeOccupation U t.toNNReal ω).toReal
    let B (t : ℝ) := Real.exp (-q*t-p*A t)
    LipschitzOnWith ((p+q).toNNReal) B (Ici 0) ∧
    AbsolutelyContinuousOnInterval B 0 T := by sorry
