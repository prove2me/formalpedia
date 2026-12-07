-- Prove2me | solution 2 for Gleason.rankOne_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:38:47.316886+00:00
-- url     : https://prove2.me/submissions/f0498a40-4869-44e8-9201-7ef00819dd67

module
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
theorem solution (v : EuclideanSpace ℂ (Fin N)) (a c : Fin N) :
    rankOne v a c = v a * conj (v c) := by 
  rfl
