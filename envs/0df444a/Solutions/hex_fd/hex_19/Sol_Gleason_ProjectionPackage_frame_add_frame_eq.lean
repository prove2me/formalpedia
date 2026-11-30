-- Prove2me | solution 1 for Gleason.ProjectionPackage.frame_add_frame_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:20:05.769328+00:00
-- url     : https://prove2.me/submissions/b7963aa7-9d7b-4627-8719-9cfe9bac4499

module
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Definitions.hex_0f.hex_20.Def_GleasonFinite_Gleason_FrameFunction
public import Theorems.hex_c9.hex_4e.Thm_Gleason_ProjectionPackage_p_rankOne_add_rankOne

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
open Gleason.ProjectionPackage
variable (OP : ProjectionPackage N)
namespace Gleason.ProjectionPackage
theorem _root_.solution {x y w w' : EuclideanSpace ℂ (Fin N)} (hxy : Orthonormal ℂ ![x, y])
    (hww : Orthonormal ℂ ![w, w']) (h : rankOne w + rankOne w' = rankOne x + rankOne y) :
    OP.frame w + OP.frame w' = OP.frame x + OP.frame y := by
  rw [← OP.p_rankOne_add_rankOne hxy, ← OP.p_rankOne_add_rankOne hww, h]
end Gleason.ProjectionPackage
