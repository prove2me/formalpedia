-- Prove2me | Theorems.hex_43.hex_63.Thm_Gleason_rankOne_real_smul
-- name    : Gleason.rankOne_real_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:51:28.667808+00:00
-- url     : https://prove2.me/theorems/4363c199-4bc6-4bb1-be9e-1488dad731ab
-- title:
--   Gleason: rank One real smul
-- statement:
--   Real scaling of a rank-one projector: `|r v⟩⟨r v| = r² |v⟩⟨v|`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L165-L171
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L165-L171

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

theorem Gleason.rankOne_real_smul (r : ℝ) (v : EuclideanSpace ℂ (Fin N)) :
    rankOne ((r : ℂ) • v) = ((r ^ 2 : ℝ) : ℂ) • rankOne v := by sorry
