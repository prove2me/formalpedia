-- Prove2me | Theorems.hex_41.hex_b4.Thm_DensityHalesJewett_centralBinom_ratio_le_inv_sqrt
-- name    : DensityHalesJewett.centralBinom_ratio_le_inv_sqrt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:00:17.404592+00:00
-- url     : https://prove2.me/theorems/41b46f9a-c453-5bd5-b231-48a280e1ebcf
-- title:
--   Density Hales Jewett: central Binom ratio le inv sqrt
-- statement:
--   The middle binomial coefficient is at most the reciprocal square-root proportion of the
--   Boolean cube.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Main.lean#L88-L92
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Main.lean#L88-L92

module
public import Definitions.hex_6a.hex_37.Def_DensityHalesJewett_DensityIncrement
public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Tactic.LinearCombination
public import Definitions.hex_ae.hex_0b.Def_DensityHalesJewett_Main
set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open DensityHalesJewett

theorem DensityHalesJewett.centralBinom_ratio_le_inv_sqrt (m : ℕ) :
    (Nat.centralBinom m : ℝ) / 4 ^ m ≤ (√(3 * m + 1))⁻¹ := by sorry
