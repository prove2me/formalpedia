-- Prove2me | Theorems.hex_10.hex_b3.Thm_Besicovitch_exists_mem_diagonal_uniformDensitySet_of_lt_lowerOneDensity
-- name    : Besicovitch.exists_mem_diagonal_uniformDensitySet_of_lt_lowerOneDensity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:11:12.959731+00:00
-- url     : https://prove2.me/theorems/10b3c832-03b8-5a48-8ef6-d9b09aff0724
-- title:
--   Besicovitch: exists mem diagonal uniform Density Set of lt lower One Density
-- statement:
--   A point strictly above level `sigma` belongs to the diagonal uniform-density exhaustion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Measure/UniformDensityCompact.lean#L52-L83
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Measure/UniformDensityCompact.lean#L52-L83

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

theorem Besicovitch.exists_mem_diagonal_uniformDensitySet_of_lt_lowerOneDensity
    {A : Set X}
    {x : X} {sigma : ℝ} (hx : x ∈ A) (hsigma : 0 ≤ sigma)
    (hdensity : ENNReal.ofReal sigma < lowerOneDensity A x) :
    ∃ n : ℕ, x ∈ uniformDensitySet (μH[1].restrict A) A
      (sigma + 1 / (n + 1 : ℝ)) n := by sorry
