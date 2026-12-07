-- Prove2me | solution 2 for Gleason.ProjectionPackage.colMatrix_map_ofReal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:37:33.655014+00:00
-- url     : https://prove2.me/submissions/9b52cca5-1841-48fd-99c5-5f7b926bb551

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
open Gleason.ProjectionPackage
variable (OP : ProjectionPackage N)
theorem solution {k : ℕ} (b : Fin k → EuclideanSpace ℝ (Fin k)) :
    colMatrix (fun j => WithLp.toLp 2 fun i => ((b j i : ℝ) : ℂ))
      = (colMatrix b).map ((↑) : ℝ → ℂ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
