-- Prove2me | Theorems.hex_46.hex_f9.Thm_Kyprianou_Ch09_McKean_mckean93PriceAssembly
-- name    : Kyprianou.Ch09.McKean.mckean93PriceAssembly
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T03:59:22.965309+00:00
-- url     : https://prove2.me/theorems/46f93870-92d6-5552-af7d-b3084c5acae6
-- title:
--   Reconcile the stopped put price with the scale candidate
-- statement:
--   Use the exact McKean stopping theorem and the same killed infimum to assemble the price, including immediate exercise.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch09.B1
open scoped NNReal
set_option autoImplicit false

/-- Exact option-price assembly from the two signed lower-passage scale
coefficients, preserving immediate exercise at and below the threshold. -/

theorem Kyprianou.Ch09.McKean.mckean93PriceAssembly {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
    (q K : ℝ) (ψ W : ℝ → ℝ)
    (hX : SourceModel P X F) (he : AEMeasurable e ν)
    (hK : 0 < K) (hDomain : McKeanDomain P ν X q e)
    (d₀ d₁ : ℝ) :
    let m := killedInfimumMoment P ν X e
    let z := Real.log (K*m)
    let W₁ := fun y => Real.exp (-y) * W y
    let A := fun y => scaleZ q W y
    let B := fun y => scaleZ (q-ψ 1) W₁ y
    m*d₁=d₀ →
    (∀ x : ℝ, z < x →
      let τ := firstStrictBelow (fun t w => x + X t w) z
      (∫ w, stoppedGain X (putGain K) q x (fun _ => 0) τ w ∂P) =
        K*(A (x-z)-d₀*W (x-z)) - Real.exp x*(B (x-z)-d₁*W₁ (x-z))) →
    0 < m ∧ ∀ x : ℝ, optionValue P F X (putGain K) q x (fun _ => 0) =
      K*A (x-z)-Real.exp x*B (x-z) := by sorry
