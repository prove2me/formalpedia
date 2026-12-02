-- Prove2me | Theorems.hex_2b.hex_8d.Thm_Besicovitch_exists_uniformDensitySet_measure_sdiff_lt
-- name    : Besicovitch.exists_uniformDensitySet_measure_sdiff_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:11:09.835601+00:00
-- url     : https://prove2.me/theorems/2b8d04fc-5302-5450-aa8a-94ea49eb9a5f
-- title:
--   Besicovitch: exists uniform Density Set measure sdiff lt
-- statement:
--   Almost-everywhere density gives an arbitrarily small exceptional set at one uniform scale.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Measure/UniformDensityCompact.lean#L88-L138
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Measure/UniformDensityCompact.lean#L88-L138

module
public import Definitions.hex_70.hex_8f.Def_Besicovitch_Measure_UniformDensity
public import Definitions.hex_37.hex_f3.Def_Besicovitch_Measure_CompactExhaustion
public import Definitions.hex_d8.hex_68.Def_Besicovitch_Measure_UniformDensityCompact
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable [BorelSpace X]
variable [SecondCountableTopology X]

theorem Besicovitch.exists_uniformDensitySet_measure_sdiff_lt
    {A : Set X} (hA : MeasurableSet A)
    {gamma : ℝ} (hgamma : 0 ≤ gamma)
    (hdensity : ∀ᵐ x ∂μH[1].restrict A,
      ENNReal.ofReal gamma < lowerOneDensity A x)
    (hfinite : μH[1] A ≠ ∞)
    {epsilon : ℝ≥0∞} (hepsilon : 0 < epsilon) :
    ∃ m : ℕ, μH[1] (A \ uniformDensitySet (μH[1].restrict A) A gamma m) < epsilon := by sorry
