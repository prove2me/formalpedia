-- Prove2me | solution 1 for Gleason.ProjectionPackage.realRestrict_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:10:15.24911+00:00
-- url     : https://prove2.me/submissions/6d098fab-0abb-4a70-9c60-eda5c0297379

module
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Theorems.hex_50.hex_4c.Thm_Gleason_ProjectionPackage_frame_nonneg
public import Theorems.hex_e7.hex_be.Thm_Gleason_ProjectionPackage_norm_realCombination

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
theorem _root_.solution {k : ℕ} {e : Fin k → EuclideanSpace ℂ (Fin N)}
    (he : Orthonormal ℂ e) {x : EuclideanSpace ℝ (Fin k)} (hx : ‖x‖ = 1) :
    0 ≤ OP.realRestrict e x := by
  exact OP.frame_nonneg (norm_realCombination he hx)
end Gleason.ProjectionPackage
