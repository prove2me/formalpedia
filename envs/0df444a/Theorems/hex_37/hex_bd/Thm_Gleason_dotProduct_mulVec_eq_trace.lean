-- Prove2me | Theorems.hex_37.hex_bd.Thm_Gleason_dotProduct_mulVec_eq_trace
-- name    : Gleason.dotProduct_mulVec_eq_trace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:13:04.912852+00:00
-- url     : https://prove2.me/theorems/37bded61-1cc6-5748-8c03-2bcaea2b1683
-- title:
--   Gleason: dot Product mul Vec eq trace
-- statement:
--   `s ⬝ᵥ A s = Tr(A · s sᵀ)`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L359-L363
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L359-L363

module
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason

theorem Gleason.dotProduct_mulVec_eq_trace (A : Matrix (Fin 3) (Fin 3) ℝ) (s : Fin 3 → ℝ) :
    s ⬝ᵥ (A *ᵥ s) = (A * vecMulVec s s).trace := by sorry
