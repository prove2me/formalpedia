-- Prove2me | Theorems.hex_2f.hex_88.Thm_DensityHalesJewett_centralBinom_ratio_sq_mul_le
-- name    : DensityHalesJewett.centralBinom_ratio_sq_mul_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:59:43.29058+00:00
-- url     : https://prove2.me/theorems/2f88f4ae-4261-588a-b48a-77aa50c4c2b9
-- title:
--   Density Hales Jewett: central Binom ratio sq mul le
-- statement:
--   A squared elementary upper bound for the normalized central binomial coefficient.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Main.lean#L63-L84
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Main.lean#L63-L84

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

theorem DensityHalesJewett.centralBinom_ratio_sq_mul_le (m : ℕ) :
    ((Nat.centralBinom m : ℝ) / 4 ^ m) ^ 2 * (3 * m + 1) ≤ 1 := by sorry
