-- Prove2me | Theorems.hex_3a.hex_7d.Thm_Kyprianou_Ch10_Bridges_conditioned_levy_never_strict_negative
-- name    : Kyprianou.Ch10.Bridges.conditioned_levy_never_strict_negative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T00:09:05.509998+00:00
-- url     : https://prove2.me/theorems/3a7d49b2-21ca-5094-bb7c-351135e7c7b6
-- title:
--   The actual conditioned Lévy law never enters the negative half-line
-- statement:
--   The finite-time density vanishes on strict exit before each integer horizon. These countably many events cover every finite strict exit.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2

open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast levyDensity)
set_option autoImplicit false

theorem Kyprianou.Ch10.Bridges.conditioned_levy_never_strict_negative
    {Ω : Type*} [m : MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (hX : Levy.HasLevyLaw X) (x : Time)
    (Q : Measure Ω)
    (hD : ∀ (r : Time) (E : Set Ω), 0 < r → MeasurableSet[levyNaturalPast X r] E →
      Q E = ∫⁻ w in E, levyDensity X x r w ∂X.law (x : ℝ)) :
    ∀ᵐ w ∂Q, Levy.firstStrictNegative X.path w = ⊤ := by sorry
