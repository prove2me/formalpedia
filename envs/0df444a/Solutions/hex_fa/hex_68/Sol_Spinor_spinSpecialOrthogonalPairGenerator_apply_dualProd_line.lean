-- Prove2me | solution 1 for Spinor.spinSpecialOrthogonalPairGenerator_apply_dualProd_line
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:15:59.082539+00:00
-- url     : https://prove2.me/submissions/3b8c31dc-53e8-4eac-880d-4dfe6921242d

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
import Theorems.hex_72.hex_4c.Thm_Spinor_pinLinearRepresentation_apply_iota_of_dualProd_line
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
variable {K : Type*} [Field K] [Invertible (2 : K)]
namespace Spinor
theorem _root_.solution
    (a b : Kˣ) (d : Module.Dual K K) (u : K) :
    (spinSpecialOrthogonalPairGenerator (Q := QuadraticForm.dualProd K K)
        (-(((a : K)⁻¹) • (LinearMap.id : Module.Dual K K)), (a : K))
        (-(((b : K)⁻¹) • (LinearMap.id : Module.Dual K K)), (b : K))
        (by simp [QuadraticForm.dualProd])
        (by simp [QuadraticForm.dualProd])).1 (d, u) =
      ((((b : K) / a) ^ 2 : K) • d, (((a : K) / b) ^ 2 : K) * u) := by
  rw [coe_spinSpecialOrthogonalPairGenerator, QuadraticMap.IsometryEquiv.mul_apply,
    pinIsometryRepresentation_apply, pinIsometryEquiv_apply]
  have hfirst :
      ((pinIsometryRepresentation (Q := QuadraticForm.dualProd K K))
          (pinIotaOfQuadraticEqNegOne (Q := QuadraticForm.dualProd K K)
            (-(((b : K)⁻¹) • (LinearMap.id : Module.Dual K K)), (b : K))
            (by simp [QuadraticForm.dualProd]))) (d, u) =
        (-((u / ((b : K) ^ 2)) : K) • (LinearMap.id : Module.Dual K K), -((b : K) ^ 2) * d 1) := by
    simpa [pinIsometryRepresentation_apply, pinIsometryEquiv_apply] using
      (pinLinearRepresentation_apply_iota_of_dualProd_line (K := K) (a := b) (d := d) (u := u))
  rw [hfirst]
  rw [pinLinearRepresentation_apply_iota_of_dualProd_line (K := K) (a := a)
    (d := -((u / ((b : K) ^ 2)) : K) • (LinearMap.id : Module.Dual K K))
    (u := -((b : K) ^ 2) * d 1)]
  have hd : ∀ x : K, d x = d 1 * x := by
    intro x
    have h := congrArg (fun e : Module.Dual K K => e x) (dualMap_eq_smul_id (K := K) d)
    simpa [LinearMap.id_apply, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using h
  apply Prod.ext
  · apply LinearMap.ext
    intro y
    simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, div_eq_mul_inv]
    rw [hd y]
    field_simp [a.ne_zero, b.ne_zero]
  · simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, div_eq_mul_inv]
    field_simp [a.ne_zero, b.ne_zero]
end Spinor
