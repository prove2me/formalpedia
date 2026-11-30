-- Prove2me | Theorems.hex_0c.hex_4b.Thm_P2M_DensityHalesJewett_Parameters___denominator_pos_a476184adaa5
-- name    : P2M_DensityHalesJewett_Parameters___denominator_pos_a476184adaa5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:44:20.08689+00:00
-- url     : https://prove2.me/theorems/0c4b9ec4-f2f6-41ae-b03b-ba677cc56ac0
-- title:
--   P2 M Density Hales Jewett Parameters   denominator pos a476184adaa5: P2 M Density Hales Jewett Parameters   denominator pos a476184adaa5
-- statement:
--   The denominator defining `θ` is positive for every admissible alphabet and density.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/Parameters.lean#L71-L77
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/Parameters.lean#L71-L77

module
public import Definitions.hex_b5.hex_da.Def_DensityHalesJewett_UniformFibers
public import Mathlib.Tactic.Linarith
public import Definitions.hex_0c.hex_49.Def_DensityHalesJewett_DensityIncrement_Parameters
set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett
open DensityHalesJewett.Parameters

theorem P2M_DensityHalesJewett_Parameters___denominator_pos_a476184adaa5 {k : ℕ} (hk : 2 ≤ k) (δ : ℝ) :
    0 < ((k + 1 : ℕ) : ℝ) ^ m₀ k δ - (k : ℝ) ^ m₀ k δ := by sorry

alias «DensityHalesJewett».«Parameters».«θ_denominator_pos» := P2M_DensityHalesJewett_Parameters___denominator_pos_a476184adaa5
