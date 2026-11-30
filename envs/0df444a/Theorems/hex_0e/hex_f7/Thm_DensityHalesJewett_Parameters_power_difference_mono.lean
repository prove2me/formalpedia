-- Prove2me | Theorems.hex_0e.hex_f7.Thm_DensityHalesJewett_Parameters_power_difference_mono
-- name    : DensityHalesJewett.Parameters.power_difference_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:44:18.57895+00:00
-- url     : https://prove2.me/theorems/0ef7d786-16d5-5d69-be6c-4aa79f81ba2e
-- title:
--   Parameters: power difference mono
-- statement:
--   The denominator in the parameter definition grows with the selected dimension.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/Parameters.lean#L51-L68
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/Parameters.lean#L51-L68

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

theorem DensityHalesJewett.Parameters.power_difference_mono (k : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    ((k + 1 : ℕ) : ℝ) ^ m - (k : ℝ) ^ m ≤
      ((k + 1 : ℕ) : ℝ) ^ n - (k : ℝ) ^ n := by sorry
