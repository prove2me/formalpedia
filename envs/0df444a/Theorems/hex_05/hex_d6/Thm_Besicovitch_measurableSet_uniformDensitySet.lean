-- Prove2me | Theorems.hex_05.hex_d6.Thm_Besicovitch_measurableSet_uniformDensitySet
-- name    : Besicovitch.measurableSet_uniformDensitySet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:10:50.264137+00:00
-- url     : https://prove2.me/theorems/05d666ae-8306-5d45-a30d-0ab9cc91ec94
-- title:
--   Besicovitch: measurable Set uniform Density Set
-- statement:
--   Uniform density sets are measurable.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Measure/UniformDensity.lean#L52-L63
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Measure/UniformDensity.lean#L52-L63

module
public import Definitions.hex_14.hex_41.Def_Besicovitch_Measure_DensityBasic
public import Mathlib.MeasureTheory.Measure.Prod
public import Definitions.hex_70.hex_8f.Def_Besicovitch_Measure_UniformDensity
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

theorem Besicovitch.measurableSet_uniformDensitySet [SecondCountableTopology X] [OpensMeasurableSpace X]
    (mu : Measure X) [SFinite mu]
    {A : Set X} (hA : MeasurableSet A) (γ : ℝ) (m : ℕ) :
    MeasurableSet (uniformDensitySet mu A γ m) := by sorry
