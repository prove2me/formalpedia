-- Prove2me | Theorems.hex_2e.hex_03.Thm_Gleason_ProjectionPackage_ext_smul
-- name    : Gleason.ProjectionPackage.ext_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:46:47.392528+00:00
-- url     : https://prove2.me/theorems/2e0345b2-86b0-5f59-816e-2b3934768dbf
-- title:
--   Projection Package: ext smul
-- statement:
--   Degree-2 homogeneity of the extension under complex scaling.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L358-L373
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L358-L373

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
open Gleason.ProjectionPackage
variable (OP : ProjectionPackage N)

theorem Gleason.ProjectionPackage.ext_smul (c : ℂ) (v : EuclideanSpace ℂ (Fin N)) : OP.ext (c • v) = ‖c‖ ^ 2 * OP.ext v := by sorry
