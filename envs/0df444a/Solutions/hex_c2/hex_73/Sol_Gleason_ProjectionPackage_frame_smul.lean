-- Prove2me | solution 1 for Gleason.ProjectionPackage.frame_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:27:00.928719+00:00
-- url     : https://prove2.me/submissions/d223f852-9828-4bb2-bbc2-b1b2fbbceab5

module
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Theorems.hex_b3.hex_42.Thm_Gleason_rankOne_smul_of_norm_one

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
theorem _root_.solution {c : ℂ} (hc : ‖c‖ = 1) (v : EuclideanSpace ℂ (Fin N)) :
    OP.frame (c • v) = OP.frame v := by
  rw [frame, frame, rankOne_smul_of_norm_one hc]
end Gleason.ProjectionPackage
