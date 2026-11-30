-- Prove2me | Theorems.hex_09.hex_b2.Thm_P2M_DensityHalesJewett_Parameters___le___div_six_21b0ff8b6ec6
-- name    : P2M_DensityHalesJewett_Parameters___le___div_six_21b0ff8b6ec6
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:44:08.590131+00:00
-- url     : https://prove2.me/theorems/09b2e984-fab5-5dc8-b33b-c4d334e56c9a
-- title:
--   P2 M Density Hales Jewett Parameters   le   div six 21b0ff8b6ec6: P2 M Density Hales Jewett Parameters   le   div six 21b0ff8b6ec6
-- statement:
--   The P2 M Density Hales Jewett Parameters   le   div six 21b0ff8b6ec6 construction uses the P2 M Density Hales Jewett Parameters   le   div six 21b0ff8b6ec6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/Parameters.lean#L165-L167
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/Parameters.lean#L165-L167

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

theorem P2M_DensityHalesJewett_Parameters___le___div_six_21b0ff8b6ec6 (k : ℕ) (δ : ℝ) : η k δ ≤ δ / 6 := by sorry

alias «DensityHalesJewett».«Parameters».«η_le_δ_div_six» := P2M_DensityHalesJewett_Parameters___le___div_six_21b0ff8b6ec6
