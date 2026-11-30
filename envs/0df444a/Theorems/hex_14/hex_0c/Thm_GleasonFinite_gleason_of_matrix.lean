-- Prove2me | Theorems.hex_14.hex_0c.Thm_GleasonFinite_gleason_of_matrix
-- name    : GleasonFinite.gleason_of_matrix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:48:45.426142+00:00
-- url     : https://prove2.me/theorems/140c2d41-c4ba-43d0-9f3f-97e847df70b2
-- title:
--   Gleason Finite: gleason of matrix
-- statement:
--   Gleason's theorem in lean-eval's form, from the matrix theorem.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Bridge.lean#L94-L118
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Bridge.lean#L94-L118

module
public import Definitions.hex_59.hex_be.Def_GleasonFinite_Defs
public import Definitions.hex_27.hex_c1.Def_GleasonFinite_Gleason_Core
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Definitions.hex_40.hex_83.Def_GleasonFinite_Bridge
set_option autoImplicit false
@[expose] public section
public section
open LeanEval.Analysis Module
open scoped ComplexOrder
open GleasonFinite
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]

theorem GleasonFinite.gleason_of_matrix (hdim : 3 ≤ finrank ℂ H) (f : FrameFunction H) :
    ∃! ρ : H →L[ℂ] H,
      ContinuousLinearMap.IsPositive ρ ∧
      reTr ρ = 1 ∧
      ∀ P : H →L[ℂ] H, IsOrthProj P → f.μ P = reTr (ρ * P) := by sorry
