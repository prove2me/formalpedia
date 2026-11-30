-- Prove2me | solution 1 for Gleason.rankOne_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:01:32.34049+00:00
-- url     : https://prove2.me/submissions/04c6aafd-0261-40da-9347-fd87cc485f64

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
namespace Gleason
theorem _root_.solution (v : EuclideanSpace ℂ (Fin N)) (a c : Fin N) :
    rankOne v a c = v a * conj (v c) := rfl
end Gleason
