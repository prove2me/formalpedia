-- Prove2me | solution 1 for Gleason.ProjectionPackage.p_rankOne_add_rankOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:13:07.215051+00:00
-- url     : https://prove2.me/submissions/44c0d77e-7553-45c2-b8f1-a6cf854dfc41

module
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Definitions.hex_0f.hex_20.Def_GleasonFinite_Gleason_FrameFunction
public import Theorems.hex_a4.hex_22.Thm_Gleason_orthonormal_pair_iff
public import Theorems.hex_6b.hex_92.Thm_Gleason_isStarProjection_rankOne
public import Theorems.hex_42.hex_06.Thm_Gleason_rankOne_mul_rankOne_of_inner_eq_zero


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
theorem _root_.solution {x y : EuclideanSpace ℂ (Fin N)} (h : Orthonormal ℂ ![x, y]) :
    OP.p (rankOne x + rankOne y) = OP.frame x + OP.frame y := by
  obtain ⟨hx, hy, hxy⟩ := orthonormal_pair_iff.mp h
  exact OP.additive _ _ (isStarProjection_rankOne hx) (isStarProjection_rankOne hy)
    (rankOne_mul_rankOne_of_inner_eq_zero hxy)
end Gleason.ProjectionPackage
