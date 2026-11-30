-- Prove2me | solution 1 for Gleason.ProjectionPackage.p_sum_rankOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:04:28.886804+00:00
-- url     : https://prove2.me/submissions/d8d80a8c-4d8e-4249-88d9-3fe5403b722b

module
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Theorems.hex_6b.hex_92.Thm_Gleason_isStarProjection_rankOne
public import Theorems.hex_42.hex_f7.Thm_Gleason_rankOne_mul_rankOne_of_orthonormal
public import Theorems.hex_7b.hex_df.Thm_Gleason_ProjectionPackage_p_sum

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
theorem _root_.solution {k : ℕ} {e : Fin k → EuclideanSpace ℂ (Fin N)} (he : Orthonormal ℂ e) :
    OP.p (∑ i, rankOne (e i)) = ∑ i, OP.frame (e i) :=
  OP.p_sum _ (fun i => isStarProjection_rankOne (he.norm_eq_one i))
    (fun _ _ hij => rankOne_mul_rankOne_of_orthonormal he hij) Finset.univ
end Gleason.ProjectionPackage
