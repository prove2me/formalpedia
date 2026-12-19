-- Prove2me | solution 1 for CVQKD.Resolution.ballMap_defect
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:18:23.306731+00:00
-- url     : https://prove2.me/submissions/6d348f0e-4ff7-4944-a491-8c9982fe50f8

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_0e.hex_c8.Def_CVQKD_Resolution_Automorphism
import Definitions.hex_df.hex_ac.Def_CVQKD_Resolution_BallAlgebra
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_66.hex_ab.Thm_CVQKD_Resolution_leftRoot_intertwining
import Theorems.hex_4f.hex_ee.Thm_CVQKD_Resolution_mixed_isUnit
import Theorems.hex_fd.hex_32.Thm_CVQKD_Resolution_one_sub_mul_conjTranspose_isUnit

noncomputable section

section
open Matrix
open scoped ComplexOrder MatrixOrder
namespace CVQKD.Resolution
open CVQKD.Fock

private theorem leftRoot_inv_intertwining (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    (leftRoot A)⁻¹ * A = A * (rightRoot A)⁻¹ := by
  let := (leftRoot_isUnit A hA).invertible
  let := (rightRoot_isUnit A hA).invertible
  apply (Matrix.inv_mul_eq_iff_eq_mul_of_invertible _ _ _).mpr
  rw [← mul_assoc, leftRoot_intertwining A hA, mul_assoc, Matrix.mul_inv_of_invertible,
    mul_one]

private theorem ballMap_left_cleared (A Z : ParameterMatrix)
    (hA : A ∈ matrixBall) (hZ : Z ∈ matrixBall) :
    (1 - Z * A.conjTranspose) * (leftRoot A)⁻¹ * ballMap A Z =
      (A - Z) * (rightRoot A)⁻¹ := by
  let := (leftRoot_isUnit A hA).invertible
  let := (rightRoot_isUnit A hA).invertible
  let := (mixed_isUnit A Z hA hZ).invertible
  have hZU : (1 - Z * A.conjTranspose) * Z = Z * (1 - A.conjTranspose * Z) := by
    noncomm_ring
  have hQ : rightRoot A = (1 - A.conjTranspose * A) * (rightRoot A)⁻¹ := by
    change rightRoot A = rightDefect A * (rightRoot A)⁻¹
    rw [← rightRoot_mul_self A hA]
    simp
  unfold ballMap
  simp only [mul_sub, mul_assoc, Matrix.inv_mul_cancel_left_of_invertible]
  rw [leftRoot_inv_intertwining A hA]
  rw [← mul_assoc (1 - Z * A.conjTranspose) Z, hZU]
  simp only [mul_assoc, Matrix.mul_inv_cancel_left_of_invertible]
  conv_lhs => rhs; rw [hQ]
  noncomm_ring

private theorem leftDefect_inv_woodbury (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    (leftDefect A)⁻¹ = 1 + A * (rightDefect A)⁻¹ * A.conjTranspose := by
  let : Invertible (leftDefect A) := hA.isUnit.invertible
  have hY : IsUnit (rightDefect A) := by
    have h := (conjTranspose_mem_matrixBall_iff A).mpr hA
    simpa [matrixBall, rightDefect] using h.isUnit
  let := hY.invertible
  have hXY : leftDefect A * A = A * rightDefect A := by
    dsimp [leftDefect, rightDefect]
    noncomm_ring
  apply Matrix.mul_right_injective_of_invertible (leftDefect A)
  dsimp only
  rw [Matrix.mul_inv_of_invertible, mul_add, mul_one,
    ← mul_assoc (leftDefect A), ← mul_assoc (leftDefect A), hXY]
  simp only [mul_assoc, Matrix.mul_inv_cancel_left_of_invertible]
  dsimp [leftDefect]
  noncomm_ring

private theorem rightDefect_inv_woodbury (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    (rightDefect A)⁻¹ = 1 + A.conjTranspose * (leftDefect A)⁻¹ * A := by
  have h := leftDefect_inv_woodbury A.conjTranspose ((conjTranspose_mem_matrixBall_iff A).mpr hA)
  simpa only [leftDefect, rightDefect, conjTranspose_conjTranspose] using h

private theorem defect_inverse_identity (A Z W : ParameterMatrix) (hA : A ∈ matrixBall) :
    (1 - Z * A.conjTranspose) * (leftDefect A)⁻¹ * (1 - A * W.conjTranspose) -
      (A - Z) * (rightDefect A)⁻¹ * (A.conjTranspose - W.conjTranspose) =
      1 - Z * W.conjTranspose := by
  have hXA := leftDefect_inv_intertwining A hA
  have hAX : A.conjTranspose * (leftDefect A)⁻¹ = (rightDefect A)⁻¹ * A.conjTranspose := by
    have h := congrArg Matrix.conjTranspose hXA
    have hX : (leftDefect A).IsHermitian := hA.isHermitian
    have hY : (rightDefect A).IsHermitian := Matrix.isHermitian_one.sub
      (Matrix.isHermitian_conjTranspose_mul_self A)
    simpa only [conjTranspose_mul, conjTranspose_nonsing_inv, hX.eq, hY.eq] using h
  have hX := leftDefect_inv_woodbury A hA
  have hY := rightDefect_inv_woodbury A hA
  have hAYA : A * (rightDefect A)⁻¹ * A.conjTranspose = (leftDefect A)⁻¹ - 1 := by
    rw [hX]
    abel
  have hAXA : A.conjTranspose * (leftDefect A)⁻¹ * A = (rightDefect A)⁻¹ - 1 := by
    rw [hY]
    abel
  calc
    _ = (leftDefect A)⁻¹ - ((leftDefect A)⁻¹ * A) * W.conjTranspose -
        Z * (A.conjTranspose * (leftDefect A)⁻¹) +
        Z * (A.conjTranspose * (leftDefect A)⁻¹ * A) * W.conjTranspose -
        (A * (rightDefect A)⁻¹ * A.conjTranspose -
          (A * (rightDefect A)⁻¹) * W.conjTranspose -
          Z * ((rightDefect A)⁻¹ * A.conjTranspose) +
          Z * (rightDefect A)⁻¹ * W.conjTranspose) := by noncomm_ring
    _ = _ := by rw [hAXA, hAYA, hXA, hAX]; noncomm_ring

private theorem ballMap_defect_cleared (A Z W : ParameterMatrix)
    (hA : A ∈ matrixBall) (hZ : Z ∈ matrixBall) (hW : W ∈ matrixBall) :
    ((1 - Z * A.conjTranspose) * (leftRoot A)⁻¹) *
      (1 - ballMap A Z * (ballMap A W).conjTranspose) *
      ((leftRoot A)⁻¹ * (1 - A * W.conjTranspose)) = 1 - Z * W.conjTranspose := by
  have hP : (leftRoot A)⁻¹ * (leftRoot A)⁻¹ = (leftDefect A)⁻¹ := by
    rw [← Matrix.mul_inv_rev, leftRoot_mul_self A hA]
  have hQ : (rightRoot A)⁻¹ * (rightRoot A)⁻¹ = (rightDefect A)⁻¹ := by
    rw [← Matrix.mul_inv_rev, rightRoot_mul_self A hA]
  have hZ' := ballMap_left_cleared A Z hA hZ
  have hW' : (ballMap A W).conjTranspose * ((leftRoot A)⁻¹ * (1 - A * W.conjTranspose)) =
      (rightRoot A)⁻¹ * (A.conjTranspose - W.conjTranspose) := by
    have h := congrArg Matrix.conjTranspose (ballMap_left_cleared A W hA hW)
    simpa only [conjTranspose_mul, conjTranspose_sub, conjTranspose_one,
      conjTranspose_conjTranspose, conjTranspose_nonsing_inv,
      (leftRoot_hermitian A).eq, (rightRoot_hermitian A).eq] using h
  calc
    _ = (1 - Z * A.conjTranspose) * ((leftRoot A)⁻¹ * (leftRoot A)⁻¹) *
        (1 - A * W.conjTranspose) -
        (((1 - Z * A.conjTranspose) * (leftRoot A)⁻¹) * ballMap A Z) *
        ((ballMap A W).conjTranspose * ((leftRoot A)⁻¹ * (1 - A * W.conjTranspose))) := by
      noncomm_ring
    _ = (1 - Z * A.conjTranspose) * (leftDefect A)⁻¹ * (1 - A * W.conjTranspose) -
        (A - Z) * ((rightRoot A)⁻¹ * (rightRoot A)⁻¹) *
          (A.conjTranspose - W.conjTranspose) := by
      rw [hP, hZ', hW']
      simp only [mul_assoc]
    _ = _ := by rw [hQ]; exact defect_inverse_identity A Z W hA
end CVQKD.Resolution
end

open Matrix
open scoped ComplexOrder MatrixOrder
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem solution (A Z W : ParameterMatrix)
    (hA : A ∈ matrixBall) (hZ : Z ∈ matrixBall) (hW : W ∈ matrixBall) :
    1 - ballMap A Z * (ballMap A W).conjTranspose =
      leftRoot A * (1 - Z * A.conjTranspose)⁻¹ * (1 - Z * W.conjTranspose) *
        (1 - A * W.conjTranspose)⁻¹ * leftRoot A := by
  let := (leftRoot_isUnit A hA).invertible
  let := (one_sub_mul_conjTranspose_isUnit Z A hZ hA).invertible
  let := (one_sub_mul_conjTranspose_isUnit A W hA hW).invertible
  have h := ballMap_defect_cleared A Z W hA hZ hW
  have h' := congrArg (fun T => leftRoot A * (1 - Z * A.conjTranspose)⁻¹ * T *
    (1 - A * W.conjTranspose)⁻¹ * leftRoot A) h
  simpa only [mul_assoc, Matrix.inv_mul_cancel_left_of_invertible,
    Matrix.mul_inv_cancel_left_of_invertible, Matrix.mul_inv_of_invertible,
    Matrix.inv_mul_of_invertible, one_mul, mul_one] using h'
