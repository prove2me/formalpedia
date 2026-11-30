-- Prove2me | solution 1 for Gleason.IsQuadraticLike.polar_neg_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:31:37.324713+00:00
-- url     : https://prove2.me/submissions/5f9c5099-f523-49b6-996b-2f3aee706571

module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.Complex.Basic
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate
open Gleason
variable {N : ℕ}
open Gleason.IsQuadraticLike
variable {q : EuclideanSpace ℂ (Fin N) → ℝ} (hq : IsQuadraticLike q)
include hq
omit hq
namespace Gleason.IsQuadraticLike
theorem _root_.solution (u v : EuclideanSpace ℂ (Fin N)) :
    polar q u (-v) = - polar q u v := by
  rw [polar, polar, ← sub_eq_add_neg, sub_neg_eq_add]; ring
end Gleason.IsQuadraticLike
