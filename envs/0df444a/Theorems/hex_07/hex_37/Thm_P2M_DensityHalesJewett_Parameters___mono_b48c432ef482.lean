-- Prove2me | Theorems.hex_07.hex_37.Thm_P2M_DensityHalesJewett_Parameters___mono_b48c432ef482
-- name    : P2M_DensityHalesJewett_Parameters___mono_b48c432ef482
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:44:35.799264+00:00
-- url     : https://prove2.me/theorems/0737387f-9d2a-57f5-a180-882193d89173
-- title:
--   P2 M Density Hales Jewett Parameters   mono b48c432ef482: P2 M Density Hales Jewett Parameters   mono b48c432ef482
-- statement:
--   The increment is monotone in the density parameter.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/Parameters.lean#L138-L153
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/Parameters.lean#L138-L153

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

theorem P2M_DensityHalesJewett_Parameters___mono_b48c432ef482 {k : ℕ} (hk : 2 ≤ k) {δ ρ : ℝ}
    (hδ : 0 < δ) (hδρ : δ ≤ ρ) : γ k δ ≤ γ k ρ := by sorry

alias «DensityHalesJewett».«Parameters».«γ_mono» := P2M_DensityHalesJewett_Parameters___mono_b48c432ef482
