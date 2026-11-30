-- Prove2me | Theorems.hex_3a.hex_7a.Thm_Kyprianou_Ch05_weightedFiniteMeasureWeak
-- name    : Kyprianou.Ch05.weightedFiniteMeasureWeak
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:00:39.442784+00:00
-- url     : https://prove2.me/theorems/3a7a1c79-3964-4887-b8f6-26854f55bad9
-- title:
--   Bounded continuous positive weighting preserves weak convergence
-- statement:
--   Bounded continuous positive weighting preserves weak convergence
-- source:
--   Kyprianou (2006), Theorem 5.13, compact moment proof.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.weightedFiniteMeasureWeak
    {I : Type} (l : Filter I) (N : I → Measure Real) (R : Measure Real)
    (hfin : ∀ i, N i univ ≠ ⊤) (hfinR : R univ ≠ ⊤)
    (hconv : ∀ f : Real → Real, Continuous f → Tendsto
      (fun i => ∫ z, f z ∂(N i)) l (nhds (∫ z, f z ∂ R)))
    (c : Real) (hc : 0 < c) :
    ∃ (A : I → FiniteMeasure Real) (B : FiniteMeasure Real),
      (∀ i, (A i : Measure Real) = (N i).withDensity
        (fun z : Real => ENNReal.ofReal ((max z c)⁻¹))) ∧
      (B : Measure Real) = R.withDensity
        (fun z : Real => ENNReal.ofReal ((max z c)⁻¹)) ∧
      Tendsto A l (nhds B) := by sorry
