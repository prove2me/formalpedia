-- Prove2me | Theorems.hex_0c.hex_e3.Thm_Gleason_invSqrtTwo_mul_self
-- name    : Gleason.invSqrtTwo_mul_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:46:43.576256+00:00
-- url     : https://prove2.me/theorems/0ce35af8-678c-4316-a603-ccdb338a4d3f
-- title:
--   Gleason: inv Sqrt Two mul self
-- statement:
--   The Gleason construction uses the inv Sqrt Two mul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L69-L71
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L69-L71

module
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Definitions.hex_0f.hex_20.Def_GleasonFinite_Gleason_FrameFunction
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}

theorem Gleason.invSqrtTwo_mul_self : invSqrtTwo * invSqrtTwo = 1 / 2 := by sorry
