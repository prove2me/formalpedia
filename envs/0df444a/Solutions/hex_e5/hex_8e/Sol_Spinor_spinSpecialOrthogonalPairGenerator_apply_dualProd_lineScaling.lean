-- Prove2me | solution 1 for Spinor.spinSpecialOrthogonalPairGenerator_apply_dualProd_lineScaling
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:15:43.468848+00:00
-- url     : https://prove2.me/submissions/8d469a60-d3c9-4677-ae46-a8f04fb301ea

import Definitions.hex_3d.hex_cc.Def_Spinor_SpinRep
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Finset.NoncommProd
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Transvection.Basic
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Theorems.hex_6c.hex_2b.Thm_Spinor_pinLinearRepresentation_apply_iota_of_dualProd_scaled_neg_dual_eq_one
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_d4.hex_d5.Thm_Spinor_spinRepresentation_apply
import Theorems.hex_20.hex_1e.Thm_Spinor_spinRepresentation_eq_one_iff
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot
attribute [local simp] Spinor.spinRepresentation_apply
attribute [local simp] Spinor.spinRepresentation_eq_one_iff



set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]
variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V) [Invertible (2 : K)] [FiniteDimensional K V]
variable {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
namespace Spinor
theorem _root_.solution
    (f : Module.Dual K W) (w : W) (hf : f w = 1) (a b : Kˣ)
    (d : Module.Dual K W) (u : W) :
    (spinSpecialOrthogonalPairGenerator (Q := QuadraticForm.dualProd K W)
        (-(((a : K)⁻¹) • f), (a : K) • w)
        (-(((b : K)⁻¹) • f), (b : K) • w)
        (by simp [QuadraticForm.dualProd, hf])
        (by simp [QuadraticForm.dualProd, hf])).1 (d, u) =
      (d + ((((b : K) / a) ^ 2 - 1) * d w : K) • f,
        u + ((((a : K) / b) ^ 2 - 1) * f u : K) • w) := by
  rw [coe_spinSpecialOrthogonalPairGenerator, QuadraticMap.IsometryEquiv.mul_apply,
    pinIsometryRepresentation_apply, pinIsometryEquiv_apply]
  have hfirst :
      ((pinIsometryRepresentation (Q := QuadraticForm.dualProd K W))
          (pinIotaOfQuadraticEqNegOne (Q := QuadraticForm.dualProd K W)
            (-(((b : K)⁻¹) • f), (b : K) • w)
            (by simp [QuadraticForm.dualProd, hf]))) (d, u) =
        (((d w - f u / ((b : K) ^ 2) : K) • f - d),
          -((((b : K) ^ 2) * d w - f u) : K) • w - u) := by
    simpa [pinIsometryRepresentation_apply, pinIsometryEquiv_apply] using
      (pinLinearRepresentation_apply_iota_of_dualProd_scaled_neg_dual_eq_one
        (K := K) (W := W) (f := f) (w := w) hf (c := b) (d := d) (u := u))
  rw [hfirst]
  rw [pinLinearRepresentation_apply_iota_of_dualProd_scaled_neg_dual_eq_one
    (K := K) (W := W) (f := f) (w := w) hf (c := a)
    (d := ((d w - f u / ((b : K) ^ 2) : K) • f - d))
    (u := -((((b : K) ^ 2) * d w - f u) : K) • w - u)]
  apply Prod.ext
  · ext x
    simp [smul_eq_mul, div_eq_mul_inv, hf, sub_eq_add_neg,
      mul_assoc, mul_left_comm, mul_comm]
    field_simp [a.ne_zero, b.ne_zero]
    ring
  · simp [smul_eq_mul, div_eq_mul_inv, hf, sub_eq_add_neg]
    let p : K := -(((b : K) ^ 2) * d w) + ((a : K) ^ 2) * (f u * (((b : K) ^ 2)⁻¹))
    let q : K := f u + -(((b : K) ^ 2) * d w)
    change p • w + (u + -(q • w)) = u + ((((a : K) * (b : K)⁻¹) ^ 2 + -1) * f u : K) • w
    have hcoef : p - q = ((((a : K) * (b : K)⁻¹) ^ 2 + -1) * f u : K) := by
      simp [p, q, pow_two, mul_assoc, mul_left_comm, mul_comm]
      field_simp [a.ne_zero, b.ne_zero]
      ring
    calc
      p • w + (u + -(q • w)) = u + (p - q) • w := by
        simp [sub_eq_add_neg, add_smul, add_assoc, add_left_comm, add_comm]
      _ = u + ((((a : K) * (b : K)⁻¹) ^ 2 + -1) * f u : K) • w := by rw [hcoef]
end Spinor
