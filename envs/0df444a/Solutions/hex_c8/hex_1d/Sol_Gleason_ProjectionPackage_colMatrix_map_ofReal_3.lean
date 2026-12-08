-- Prove2me | solution 3 for Gleason.ProjectionPackage.colMatrix_map_ofReal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:24:10.86456+00:00
-- url     : https://prove2.me/submissions/e6d5b68b-a8a4-4440-9dd0-c5cc6ec557de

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
