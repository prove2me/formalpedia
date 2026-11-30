-- Prove2me | Theorems.hex_44.hex_3a.Thm_DensityHalesJewett_density_near_average
-- name    : DensityHalesJewett.density_near_average
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:49:53.267836+00:00
-- url     : https://prove2.me/theorems/443a3cff-f939-592c-b252-95b8d50c45de
-- title:
--   Density Hales Jewett: density near average
-- statement:
--   If a function has average at least `δ - η²/2` but never reaches `δ + η²/2`, then it is at
--   least `δ - 2η` on all but an `η`-fraction of its domain.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/CorrelatedFibers.lean#L436-L460
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/CorrelatedFibers.lean#L436-L460

module
public import Definitions.hex_0c.hex_49.Def_DensityHalesJewett_DensityIncrement_Parameters
public import Definitions.hex_6b.hex_1d.Def_DensityHalesJewett_Insensitive
public import Mathlib.Tactic.Linarith
public import Definitions.hex_83.hex_ba.Def_DensityHalesJewett_DensityIncrement_CorrelatedFibers
set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett

theorem DensityHalesJewett.density_near_average {X : Type*} [Fintype X] [Nonempty X]
    (f : X → ℝ) (δ η : ℝ) (hη₀ : 0 < η)
    (havg : δ - η ^ 2 / 2 ≤ 𝔼 x : X, f x)
    (hupper : ∀ x, f x < δ + η ^ 2 / 2) :
    1 - η ≤ ((Finset.univ.filter fun x ↦ δ - 2 * η ≤ f x).dens : ℝ) := by sorry
