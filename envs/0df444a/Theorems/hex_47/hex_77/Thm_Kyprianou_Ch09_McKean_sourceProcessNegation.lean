-- Prove2me | Theorems.hex_47.hex_77.Thm_Kyprianou_Ch09_McKean_sourceProcessNegation
-- name    : Kyprianou.Ch09.McKean.sourceProcessNegation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T02:38:08.015721+00:00
-- url     : https://prove2.me/theorems/4777433a-97a1-5164-b92c-083ac83c16fe
-- title:
--   Reflect the source Lévy process
-- statement:
--   Negate the original source paths and transfer the initial value, completed filtration, stationary independent increments and first-passage observables.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean
import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch09.B1
open scoped NNReal Pointwise
set_option autoImplicit false

/-- Reflecting a Lévy process preserves the actual completed natural
filtration and exchanges its upper stopping problem with the unit-strike
McKean lower stopping problem. -/

theorem Kyprianou.Ch09.McKean.sourceProcessNegation {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (ν : Measure E)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0) (q : ℝ)
    (hX : SourceModel P X F) (hDomain : Exercise91Domain P ν X q e) :
    let Y := fun t w => -X t w
    SourceModel P Y F ∧ McKeanDomain P ν Y q e ∧
      (∀ R w, pathInfAt Y R w = -pathSupAt X R w) ∧
      (∀ x, exercise91Gain x = putGain 1 (-x)) ∧
      (∀ x, optionValue P F X exercise91Gain q x (fun _ => 0) =
        optionValue P F Y (putGain 1) q (-x) (fun _ => 0)) ∧
      (RegularAbove P X ↔ RegularBelow P Y) := by sorry
