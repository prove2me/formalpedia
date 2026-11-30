-- Prove2me | Theorems.hex_26.hex_54.Thm_Kyprianou_Ch05_weightedProductKernelBoundV1
-- name    : Kyprianou.Ch05.weightedProductKernelBoundV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:35:00.413472+00:00
-- url     : https://prove2.me/theorems/265489cd-8899-4803-b8c7-31156d26cf6e
-- title:
--   weightedProductKernelBoundV1
-- statement:
--   Bound a future-path kernel on the positive-weight stopped marks and integrate the resulting constant upper bound.
-- source:
--   Kyprianou (2006), Chapter 5, Lemmas 5.10–5.11

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology

theorem Kyprianou.Ch05.weightedProductKernelBoundV1
    {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (mu : Measure A) (nu : Measure B) [IsProbabilityMeasure nu]
    (W : A → ENNReal) (K : A × B → ENNReal) (c : ENNReal)
    (hW : Measurable W) (hK : Measurable K)
    (h : ∀ᵐ a ∂mu, W a ≠ 0 → (∫⁻ b, K (a,b) ∂nu) ≤ c) :
    (∫⁻ a, W a*(∫⁻ b, K (a,b) ∂nu) ∂mu) ≤
      (∫⁻ a, W a ∂mu)*c := by sorry
