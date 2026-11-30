-- Prove2me | Theorems.hex_3d.hex_6d.Thm_Kyprianou_Ch05_pointFamilyNullSetNoActiveMarkV1
-- name    : Kyprianou.Ch05.pointFamilyNullSetNoActiveMarkV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T09:50:33.101226+00:00
-- url     : https://prove2.me/theorems/3d6d5a86-4a26-57a7-b2d0-796fba26e8f2
-- title:
--   pointFamilyNullSetNoActiveMarkV1
-- statement:
--   A point family cannot have an active point in a measurable set of zero Poisson random measure. Apply the atomic integration identity to the indicator of that set.
-- source:
--   Kyprianou (2006), Chapter 5, Exercise 5.4.

import Theorems.hex_15.hex_a5.Thm_Kyprianou_Ch05_pointFamilyPairLIntegralV1
import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
open MeasureTheory ProbabilityTheory Filter Set Complex Topology Kyprianou.Ch05
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.pointFamilyNullSetNoActiveMarkV1
    {Ω E : Type} [MeasurableSpace E] (K : ℕ → Ω → ℕ) (Z : ℕ → ℕ → Ω → E)
    (w : Ω) (B : Set E) (hB : MeasurableSet B)
    (hz : poissonRandomMeasure K Z w B = 0)
    (i : ℕ × ℕ) (hi : i.2 < K i.1 w) : Z i.1 i.2 w ∉ B := by sorry
