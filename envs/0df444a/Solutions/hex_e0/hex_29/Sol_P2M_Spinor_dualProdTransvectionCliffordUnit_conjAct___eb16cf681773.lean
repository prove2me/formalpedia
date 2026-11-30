-- Prove2me | solution 1 for P2M_Spinor_dualProdTransvectionCliffordUnit_conjAct___eb16cf681773
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:01:51.474018+00:00
-- url     : https://prove2.me/submissions/c8b5f3d0-3c50-42e6-b752-8dd02f3fc96b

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
omit [Invertible (2 : K)]
namespace Spinor
theorem _root_.solution
    (δ : Module.Dual K W) (w : W) (hδ : δ w = 0)
    (d : Module.Dual K W) (u : W) :
    ConjAct.toConjAct
        (dualProdTransvectionCliffordUnit (K := K) (W := W) δ w hδ) •
          CliffordAlgebra.ι (QuadraticForm.dualProd K W) (d, u) =
      CliffordAlgebra.ι (QuadraticForm.dualProd K W) (d + (d w : K) • δ, u - (δ u : K) • w) := by
  let Qd : QuadraticForm K (Module.Dual K W × W) := QuadraticForm.dualProd K W
  let a : Module.Dual K W × W := (δ, 0)
  let b : Module.Dual K W × W := (0, w)
  let z : Module.Dual K W × W := (d, u)
  let n : CliffordAlgebra Qd := CliffordAlgebra.ι Qd a * CliffordAlgebra.ι Qd b
  have hn_left :
      n * CliffordAlgebra.ι Qd z =
        (d w : K) • CliffordAlgebra.ι Qd a -
          CliffordAlgebra.ι Qd a * CliffordAlgebra.ι Qd z * CliffordAlgebra.ι Qd b := by
    dsimp [n]
    calc
      CliffordAlgebra.ι Qd a * CliffordAlgebra.ι Qd b * CliffordAlgebra.ι Qd z =
          CliffordAlgebra.ι Qd a *
            (algebraMap K (CliffordAlgebra Qd) (d w) -
              CliffordAlgebra.ι Qd z * CliffordAlgebra.ι Qd b) := by
                rw [mul_assoc, CliffordAlgebra.ι_mul_ι_comm (Q := Qd) b z]
                rw [show QuadraticMap.polar Qd b z = d w by
                  simp [QuadraticMap.polar, Qd, b, z]]
      _ = (d w : K) • CliffordAlgebra.ι Qd a -
          CliffordAlgebra.ι Qd a * CliffordAlgebra.ι Qd z * CliffordAlgebra.ι Qd b := by
            rw [mul_sub]
            rw [show
              CliffordAlgebra.ι Qd a * algebraMap K (CliffordAlgebra Qd) (d w) =
                algebraMap K (CliffordAlgebra Qd) (d w) * CliffordAlgebra.ι Qd a by
                  exact (Algebra.commutes (A := CliffordAlgebra Qd) (d w)
                    (CliffordAlgebra.ι Qd a)).symm]
            rw [← Algebra.smul_def, mul_assoc]
  have hn_right :
      CliffordAlgebra.ι Qd z * n =
        (δ u : K) • CliffordAlgebra.ι Qd b -
          CliffordAlgebra.ι Qd a * CliffordAlgebra.ι Qd z * CliffordAlgebra.ι Qd b := by
    dsimp [n]
    calc
      CliffordAlgebra.ι Qd z * (CliffordAlgebra.ι Qd a * CliffordAlgebra.ι Qd b) =
          (algebraMap K (CliffordAlgebra Qd) (δ u) -
            CliffordAlgebra.ι Qd a * CliffordAlgebra.ι Qd z) * CliffordAlgebra.ι Qd b := by
              rw [← mul_assoc, CliffordAlgebra.ι_mul_ι_comm (Q := Qd) z a]
              rw [show QuadraticMap.polar Qd z a = δ u by
                simp [QuadraticMap.polar, Qd, z, a]]
      _ = (δ u : K) • CliffordAlgebra.ι Qd b -
          CliffordAlgebra.ι Qd a * CliffordAlgebra.ι Qd z * CliffordAlgebra.ι Qd b := by
            rw [sub_mul, ← Algebra.smul_def, mul_assoc]
  have hnzn : n * CliffordAlgebra.ι Qd z * n = 0 := by
    have hleft :
        ((d w : K) • CliffordAlgebra.ι Qd a) * n = 0 := by
      calc
        ((d w : K) • CliffordAlgebra.ι Qd a) * n =
            (d w : K) • ((CliffordAlgebra.ι Qd a * CliffordAlgebra.ι Qd a) *
              CliffordAlgebra.ι Qd b) := by
                dsimp [n]
                rw [smul_mul_assoc, mul_assoc]
        _ = 0 := by
          rw [CliffordAlgebra.ι_sq_scalar]
          simp [Qd, a]
    have hright :
        (CliffordAlgebra.ι Qd a * CliffordAlgebra.ι Qd z * CliffordAlgebra.ι Qd b) * n = 0 := by
      calc
        (CliffordAlgebra.ι Qd a * CliffordAlgebra.ι Qd z * CliffordAlgebra.ι Qd b) * n =
            CliffordAlgebra.ι Qd a * CliffordAlgebra.ι Qd z *
              (CliffordAlgebra.ι Qd b * CliffordAlgebra.ι Qd a * CliffordAlgebra.ι Qd b) := by
                dsimp [n]
                simp [mul_assoc]
        _ = 0 := by
          rw [CliffordAlgebra.ι_mul_ι_mul_ι]
          rw [show QuadraticMap.polar Qd b a = δ w by simp [QuadraticMap.polar, Qd, a, b]]
          rw [hδ]
          simp [Qd, a, b]
    rw [hn_left, sub_mul, hleft, hright]
    simp
  rw [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct]
  change (1 + n) * CliffordAlgebra.ι Qd z * (1 - n) =
    CliffordAlgebra.ι Qd (d + (d w : K) • δ, u - (δ u : K) • w)
  have hexpand :
      (1 + n) * CliffordAlgebra.ι Qd z * (1 - n) =
        CliffordAlgebra.ι Qd z + (n * CliffordAlgebra.ι Qd z - CliffordAlgebra.ι Qd z * n) -
          n * CliffordAlgebra.ι Qd z * n := by
    calc
      (1 + n) * CliffordAlgebra.ι Qd z * (1 - n) =
          ((1 + n) * CliffordAlgebra.ι Qd z) * (1 - n) := by
            rw [mul_assoc]
      _ = (CliffordAlgebra.ι Qd z + n * CliffordAlgebra.ι Qd z) * (1 - n) := by
            rw [add_mul, one_mul]
      _ = (CliffordAlgebra.ι Qd z + n * CliffordAlgebra.ι Qd z) * 1 -
          (CliffordAlgebra.ι Qd z + n * CliffordAlgebra.ι Qd z) * n := by
            rw [mul_sub]
      _ = CliffordAlgebra.ι Qd z + n * CliffordAlgebra.ι Qd z -
          (CliffordAlgebra.ι Qd z * n + n * CliffordAlgebra.ι Qd z * n) := by
            rw [mul_one, add_mul, mul_assoc]
      _ = CliffordAlgebra.ι Qd z + (n * CliffordAlgebra.ι Qd z - CliffordAlgebra.ι Qd z * n) -
          n * CliffordAlgebra.ι Qd z * n := by
            abel
  have hcomm :
      n * CliffordAlgebra.ι Qd z - CliffordAlgebra.ι Qd z * n =
        (d w : K) • CliffordAlgebra.ι Qd a - (δ u : K) • CliffordAlgebra.ι Qd b := by
    rw [hn_left, hn_right]
    simpa using sub_sub_sub_cancel_right
      ((d w : K) • CliffordAlgebra.ι Qd a)
      ((δ u : K) • CliffordAlgebra.ι Qd b)
      (CliffordAlgebra.ι Qd a * CliffordAlgebra.ι Qd z * CliffordAlgebra.ι Qd b)
  calc
    (1 + n) * CliffordAlgebra.ι Qd z * (1 - n) =
        CliffordAlgebra.ι Qd z + (n * CliffordAlgebra.ι Qd z - CliffordAlgebra.ι Qd z * n) -
          n * CliffordAlgebra.ι Qd z * n := hexpand
    _ = CliffordAlgebra.ι Qd z + ((d w : K) • CliffordAlgebra.ι Qd a - (δ u : K) • CliffordAlgebra.ι Qd b) := by
      rw [hcomm, hnzn]
      simp
    _ = CliffordAlgebra.ι Qd (d + (d w : K) • δ, u - (δ u : K) • w) := by
      have hzsum : z + (d w : K) • a - (δ u : K) • b = (d + (d w : K) • δ, u - (δ u : K) • w) := by
        ext <;> simp [a, b, z, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
      rw [← hzsum]
      rw [map_sub, map_add, map_smul, map_smul]
      rw [sub_eq_add_neg]
      conv_rhs => rw [sub_eq_add_neg]
      simpa [add_assoc]
end Spinor
