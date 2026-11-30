-- Prove2me | solution 1 for Gleason.ProjectionPackage.orthonormal_realCombination
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:44:44.825313+00:00
-- url     : https://prove2.me/submissions/d14e93d7-8798-4043-8ba8-7c3cfca91a56

module
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
public import Theorems.hex_e4.hex_a2.Thm_Gleason_conjTranspose_mul_colMatrix_apply
public import Theorems.hex_27.hex_85.Thm_Gleason_conjTranspose_mul_colMatrix_of_orthonormal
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
theorem _root_.solution {k : ℕ} {e : Fin k → EuclideanSpace ℂ (Fin N)}
    (he : Orthonormal ℂ e) {b : Fin k → EuclideanSpace ℝ (Fin k)} (hb : Orthonormal ℝ b) :
    Orthonormal ℂ fun j => realCombination e (b j) := by
  rw [orthonormal_iff_ite]
  intro j l
  have hcol : colMatrix (fun j => realCombination e (b j))
      = colMatrix e * (colMatrix b).map ((↑) : ℝ → ℂ) := by
    ext a j
    simp [realCombination, colMatrix_apply, Matrix.mul_apply, mul_comm]
  have hgram := conjTranspose_mul_colMatrix_apply (fun j => realCombination e (b j)) j l
  rw [hcol, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (colMatrix e)ᴴ,
    conjTranspose_mul_colMatrix_of_orthonormal he, Matrix.one_mul] at hgram
  rw [← hgram]
  have hB := conjTranspose_mul_colMatrix_of_orthonormal hb
  have hBc : ((colMatrix b).map ((↑) : ℝ → ℂ))ᴴ * (colMatrix b).map ((↑) : ℝ → ℂ)
      = ((colMatrix b)ᴴ * colMatrix b).map ((↑) : ℝ → ℂ) := by
    ext i i'
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.conj_ofReal]
  rw [hBc, hB]
  simp only [Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp
end Gleason.ProjectionPackage
