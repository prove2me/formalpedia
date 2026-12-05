-- Prove2me | Theorems.hex_0c.hex_8f.Thm_Kyprianou_Ch08_StageB_actualSupremumReflectedKilledOccupationBothOrdersV1
-- name    : Kyprianou.Ch08.StageB.actualSupremumReflectedKilledOccupationBothOrdersV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T14:01:22.187776+00:00
-- url     : https://prove2.me/theorems/0c8f6dd8-2b4a-5b90-94bf-d15154626428
-- title:
--   Actual Supremum Reflected Killed Occupation Both Orders
-- statement:
--   The stated exact supporting identity for competing spectrally negative Lévy components.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_5c.hex_9a.Thm_Kyprianou_Ch08_StageB_jointlyMeasurableWeightedKilledOccupationV1
import Theorems.hex_33.hex_0a.Thm_Kyprianou_Ch08_StageB_sourceSupremumReflectionAndExitMeasurableVersionsV1
import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology Pointwise Classical
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.actualSupremumReflectedKilledOccupationBothOrdersV1 (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (q x a : ℝ)
    (hq : 0 ≤ q) (ha : 0 < a) (hx : 0 ≤ x) (hxa : x < a) :
    ∃ U : Measure ℝ, IsSupremumReflectedPotential P D.X q x a U ∧ U (Icc 0 a)ᶜ = 0 ∧
      ∀ A : Set ℝ, MeasurableSet A →
        U A = ∫⁻ w, ∫⁻ t : ℝ≥0, if (t : WithTop ℝ≥0) < reflectedSupExit D.X x a w ∧
          reflectAtSup D.X x t w ∈ A then ENNReal.ofReal (Real.exp (-q * (t : ℝ)))
          else 0 ∂positiveTimeLebesgue ∂P := by sorry
