-- Prove2me | solution 1 for SYK.MatrixAnalysis.toEuclideanLin_conj_diagonal_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:31:48.121888+00:00
-- url     : https://prove2.me/submissions/0e99ad01-2fe9-461b-9205-1b54bbd475a1

module
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_d3.hex_2c.Def_SYK_Analysis_Matrix_SingularValues

set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open SYK SYK.MatrixAnalysis
open scoped InnerProductSpace
open Finset
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
namespace SYK.MatrixAnalysis
theorem _root_.solution (H : Matrix n n 𝕜) (hH : H.IsHermitian)
    (ν : n → ℝ) (j : n) :
    Matrix.toEuclideanLin ((↑hH.eigenvectorUnitary : Matrix n n 𝕜) *
        Matrix.diagonal (fun i => (ν i : 𝕜)) * star (↑hH.eigenvectorUnitary : Matrix n n 𝕜))
      (hH.eigenvectorBasis j) = (ν j : 𝕜) • hH.eigenvectorBasis j := by
  open Matrix in
  have h : ((↑hH.eigenvectorUnitary : Matrix n n 𝕜) *
        Matrix.diagonal (fun i => (ν i : 𝕜)) * star (↑hH.eigenvectorUnitary : Matrix n n 𝕜)) *ᵥ
      ⇑(hH.eigenvectorBasis j) = (ν j : 𝕜) • ⇑(hH.eigenvectorBasis j) := by
    rw [← Matrix.mulVec_mulVec, hH.star_eigenvectorUnitary_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.diagonal_mulVec_single, mul_one, ← hH.eigenvectorUnitary_mulVec, ← Matrix.mulVec_smul]
    congr 1
    ext i
    simp [Pi.single_apply]
  rw [Matrix.toLpLin_apply]
  apply PiLp.ext
  intro i
  rw [h]
  rfl
end SYK.MatrixAnalysis
