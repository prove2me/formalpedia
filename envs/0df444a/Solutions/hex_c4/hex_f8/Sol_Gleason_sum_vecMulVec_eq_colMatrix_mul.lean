-- Prove2me | solution 1 for Gleason.sum_vecMulVec_eq_colMatrix_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:47:04.873217+00:00
-- url     : https://prove2.me/submissions/c7c70821-6852-4947-9abe-d2c68b7ce3f4

module
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
attribute [local simp] Gleason.colMatrix_apply

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {𝕜 : Type*} [RCLike 𝕜] {N k : ℕ}
namespace Gleason
theorem _root_.solution (e : Fin k → EuclideanSpace 𝕜 (Fin N)) :
    ∑ i, vecMulVec (⇑(e i)) (star ⇑(e i)) = colMatrix e * (colMatrix e)ᴴ := by
  ext a c
  simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.vecMulVec_apply]
end Gleason
