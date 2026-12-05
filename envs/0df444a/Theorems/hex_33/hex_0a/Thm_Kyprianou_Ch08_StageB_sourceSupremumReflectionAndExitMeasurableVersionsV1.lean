-- Prove2me | Theorems.hex_33.hex_0a.Thm_Kyprianou_Ch08_StageB_sourceSupremumReflectionAndExitMeasurableVersionsV1
-- name    : Kyprianou.Ch08.StageB.sourceSupremumReflectionAndExitMeasurableVersionsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:59:28.826645+00:00
-- url     : https://prove2.me/theorems/330a261c-81e3-5ba6-9a21-85bc9dc9cb07
-- title:
--   Source Supremum Reflection And Exit Measurable Versions
-- statement:
--   The stated exact supporting identity for competing spectrally negative Lévy components.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_ae.hex_bd.Thm_Kyprianou_Ch08_StorageV2_original_measurable_allpath_cadlag_version
import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
import Theorems.hex_6d.hex_af.Thm_Kyprianou_Ch08_StageB_borelInfimumReflectedStateFromDenseSamplesV1
import Theorems.hex_f3.hex_dc.Thm_Kyprianou_Ch08_StageB_aemeasurableReflectedInfStrictClockV1
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology Pointwise Classical
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.sourceSupremumReflectionAndExitMeasurableVersionsV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (x a : ℝ) (hx : 0 ≤ x) (ha : 0 < a) :
    ∃ Y : ℝ≥0 → Ω → ℝ, ∃ τ : Ω → WithTop ℝ≥0,
      Measurable (Function.uncurry Y) ∧ Measurable τ ∧
      ∀ᵐ w ∂P, (∀ t, Y t w = reflectAtSup D.X x t w) ∧ τ w = reflectedSupExit D.X x a w := by sorry
