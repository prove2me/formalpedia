-- Prove2me | Theorems.hex_2d.hex_d9.Thm_Gleason_mem_descent_of_equator
-- name    : Gleason.mem_descent_of_equator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:14:32.375734+00:00
-- url     : https://prove2.me/theorems/2dd9f7c2-9202-4e06-8cf7-42c2b1ee580f
-- title:
--   Gleason: mem descent of equator
-- statement:
--   A point of the equator orthogonal to `s` lies on the descent through `s`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L96-L101
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L96-L101

module
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Ring.Pow
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace ComplexConjugate
open Gleason

theorem Gleason.mem_descent_of_equator {p s t : EuclideanSpace ℝ (Fin 3)} (ht : t ∈ equator p)
    (hts : ⟪t, s⟫_ℝ = 0) : t ∈ descent p s := by sorry
