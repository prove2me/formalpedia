-- Prove2me | Theorems.hex_23.hex_ff.Thm_Noba2021_Bridges_cappedFiltrationCoordinate
-- name    : Noba2021.Bridges.cappedFiltrationCoordinate
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:22:08.708205+00:00
-- url     : https://prove2.me/theorems/23ff6061-6c98-55d9-a59b-9b5c86642a86
-- title:
--   Past-coordinate measurability of double reflection
-- statement:
--   At a fixed time, both deterministic regulators are measurable with respect to any sigma-field measuring the past input coordinates.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Theorems.hex_c0.hex_d6.Thm_Kyprianou_Ch08_StorageV2_capped_regulators_coordinate_measurable
import Theorems.hex_4b.hex_17.Thm_Noba2021_Bridges_stoppedCoordinatePathHyp
import Theorems.hex_78.hex_19.Thm_Noba2021_Bridges_reflectionPrefix
import Mathlib.Tactic
open MeasureTheory Set
open Kyprianou.Ch08.StorageV2 Kyprianou.Ch08.StorageV2.DeterministicConstruction
set_option autoImplicit false

theorem Noba2021.Bridges.cappedFiltrationCoordinate {Ω : Type} [MeasurableSpace Ω]
    (Y : Ω → ℝ → ℝ) (a T : ℝ) (hT : 0 ≤ T) (hy : ∀ ω, PathHyp (Y ω) a)
    (hYm : ∀ s ≤ T, Measurable (fun ω => Y ω s)) :
    Measurable (fun ω => Lst (Y ω) a T) ∧ Measurable (fun ω => Rst (Y ω) a T) := by sorry
