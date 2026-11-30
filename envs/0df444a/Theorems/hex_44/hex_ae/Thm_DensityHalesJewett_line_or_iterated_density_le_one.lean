-- Prove2me | Theorems.hex_44.hex_ae.Thm_DensityHalesJewett_line_or_iterated_density_le_one
-- name    : DensityHalesJewett.line_or_iterated_density_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:01:26.839472+00:00
-- url     : https://prove2.me/theorems/44aeed41-00f2-59a0-a2a3-f89047676abb
-- title:
--   Density Hales Jewett: line or iterated density le one
-- statement:
--   Iterate the density-increment dichotomy along a backward dimension schedule.
--
--   Pull back the family after each increment and compose the resulting nested subspaces.  A line in
--   any parameter cube gives a line in the original family.  Otherwise monotonicity of `Parameters.γ`
--   raises the density by at least `Parameters.γ k δ / 2` at every stage, and the final relative
--   density is at most one.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Main.lean#L381-L396
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Main.lean#L381-L396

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

theorem DensityHalesJewett.line_or_iterated_density_le_one {k R n : ℕ} (hk : 2 ≤ k) (hDHJ : HasDensityHJ k)
    {δ : ℝ} (hδ : 0 < δ) (d : ℕ → ℕ)
    (hd : ∀ j, j ≤ R → 1 ≤ d j)
    (hstep : ∀ j, j < R →
      incrementBound k (d (j + 1)) (δ + (j : ℝ) * (Parameters.γ k δ / 2)) ≤ d j)
    (hn : d 0 ≤ n) (A : Finset (Fin n → Fin (k + 1))) (hA : δ ≤ (A.dens : ℝ)) :
    (∃ l : Combinatorics.Line (Fin (k + 1)) (Fin n), ∀ a, l a ∈ A) ∨
      δ + (R : ℝ) * (Parameters.γ k δ / 2) ≤ 1 := by sorry
