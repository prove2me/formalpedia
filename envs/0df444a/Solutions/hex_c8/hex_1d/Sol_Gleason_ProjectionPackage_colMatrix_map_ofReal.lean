-- Prove2me | solution 1 for Gleason.ProjectionPackage.colMatrix_map_ofReal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:01:40.454695+00:00
-- url     : https://prove2.me/submissions/856e77c7-a0de-4d6d-bfe1-fed6a78e4a7f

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
variable {N : ℕ}
open Gleason.ProjectionPackage
variable (OP : ProjectionPackage N)
namespace Gleason.ProjectionPackage
theorem _root_.solution {k : ℕ} (b : Fin k → EuclideanSpace ℝ (Fin k)) :
    colMatrix (fun j => WithLp.toLp 2 fun i => ((b j i : ℝ) : ℂ))
      = (colMatrix b).map ((↑) : ℝ → ℂ) := by
  ext a i
  rfl
end Gleason.ProjectionPackage
