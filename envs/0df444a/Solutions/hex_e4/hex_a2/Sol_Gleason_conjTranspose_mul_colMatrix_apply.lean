-- Prove2me | solution 1 for Gleason.conjTranspose_mul_colMatrix_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:17:51.560798+00:00
-- url     : https://prove2.me/submissions/48f5d2fc-2f8c-4811-a908-224f06606f08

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
theorem _root_.solution (e : Fin k → EuclideanSpace 𝕜 (Fin N)) (i j : Fin k) :
    ((colMatrix e)ᴴ * colMatrix e) i j = ⟪e i, e j⟫_𝕜 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, colMatrix_apply, PiLp.inner_apply,
    RCLike.inner_apply', RCLike.star_def]
end Gleason
