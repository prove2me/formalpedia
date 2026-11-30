-- Prove2me | solution 1 for Spinor.complementaryLineScalings_eq_transvection_four
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:02:00.993377+00:00
-- url     : https://prove2.me/submissions/45798214-60cf-437e-b33f-f658309d2383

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
    (f g : Module.Dual K W) (w u : W)
    (hf : f w = 1) (hg : g u = 1) (hfu : f u = 0) (hgw : g w = 0)
    (a : Kˣ) :
    lineScalingLinearEquiv (f := f) (w := w) hf a *
        lineScalingLinearEquiv (f := g) (w := u) hg a⁻¹ =
      LinearEquiv.transvection (f := -g) (v := (((1 : K) - (a : K)) • w))
        (by simp [hgw]) *
      LinearEquiv.transvection (f := -f) (v := ((-1 : K) • u))
        (by simp [hfu]) *
      LinearEquiv.transvection (f := -g) (v := (((1 : K) - (a : K)⁻¹) • w))
        (by simp [hgw]) *
      LinearEquiv.transvection (f := -f) (v := ((a : K) • u))
        (by simp [hfu]) := by
  ext x
  let eL : W ≃ₗ[K] W :=
    lineScalingLinearEquiv (f := f) (w := w) hf a *
      lineScalingLinearEquiv (f := g) (w := u) hg a⁻¹
  let t1 : W ≃ₗ[K] W :=
    LinearEquiv.transvection (f := -g) (v := (((1 : K) - (a : K)) • w))
      (by simp [hgw])
  let t2 : W ≃ₗ[K] W :=
    LinearEquiv.transvection (f := -f) (v := ((-1 : K) • u))
      (by simp [hfu])
  let t3 : W ≃ₗ[K] W :=
    LinearEquiv.transvection (f := -g) (v := (((1 : K) - (a : K)⁻¹) • w))
      (by simp [hgw])
  let t4 : W ≃ₗ[K] W :=
    LinearEquiv.transvection (f := -f) (v := ((a : K) • u))
      (by simp [hfu])
  let eR : W ≃ₗ[K] W := t1 * t2 * t3 * t4
  change eL x = eR x
  let z : W := x - (f x : K) • w - (g x : K) • u
  have hx : x = (f x : K) • w + (g x : K) • u + z := by
    dsimp [z]
    abel
  have hfz : f z = 0 := by
    dsimp [z]
    simp [hf, hfu]
  have hgz : g z = 0 := by
    dsimp [z]
    simp [hg, hgw]
  have hz_left : eL z = z := by
    dsimp [eL]
    simp [lineScalingLinearEquiv_apply, hfz, hgz]
  have hw_left : eL w = (a : K) • w := by
    dsimp [eL]
    simp [lineScalingLinearEquiv_apply, hf, hg, hfu, hgw, smul_smul,
      mul_assoc, mul_left_comm, mul_comm]
    calc
      w + (((a : K) - 1 : K) • w) = (((1 : K) + ((a : K) - 1)) : K) • w := by
        rw [add_smul, one_smul]
      _ = (a : K) • w := by
        congr 1
        ring
  have hu_left : eL u = ((a : K)⁻¹) • u := by
    dsimp [eL]
    simp [lineScalingLinearEquiv_apply, hf, hg, hfu, hgw, smul_smul,
      mul_assoc, mul_left_comm, mul_comm]
    calc
      u + ((((a : K)⁻¹) - 1 : K) • u) = (((1 : K) + (((a : K)⁻¹) - 1)) : K) • u := by
        rw [add_smul, one_smul]
      _ = ((a : K)⁻¹) • u := by
        congr 1
        ring
  have hz_right : eR z = z := by
    dsimp [eR, t1, t2, t3, t4]
    simp [LinearEquiv.mul_apply, LinearMap.transvection.apply, hfz, hgz, sub_eq_add_neg]
  have ht4w : t4 w = w - (a : K) • u := by
    dsimp [t4]
    simp [LinearMap.transvection.apply, hf, hfu, sub_eq_add_neg, smul_smul, mul_assoc, mul_comm]
  have ht3w : t3 (t4 w) = (a : K) • w - (a : K) • u := by
    rw [ht4w]
    dsimp [t3]
    have hg_t4w : g (w - (a : K) • u) = -(a : K) := by
      simp [hg, hgw]
    rw [LinearMap.transvection.apply, show (-g) (w - (a : K) • u) = (a : K) by simpa [hg_t4w]]
    have hwcoeff : w + (a : K) • ((((1 : K) - (a : K)⁻¹) : K) • w) = (a : K) • w := by
      rw [smul_smul]
      calc
        w + (((a : K) * (((1 : K) - (a : K)⁻¹) : K)) : K) • w =
            (((1 : K) + (a : K) * (((1 : K) - (a : K)⁻¹) : K)) : K) • w := by
              rw [add_smul, one_smul]
        _ = (a : K) • w := by
          field_simp [a.ne_zero]
          ring
    calc
      w - (a : K) • u + (a : K) • ((((1 : K) - (a : K)⁻¹) : K) • w) =
          (w + (a : K) • ((((1 : K) - (a : K)⁻¹) : K) • w)) - (a : K) • u := by
            abel
      _ = (a : K) • w - (a : K) • u := by rw [hwcoeff]
  have ht2w : t2 (t3 (t4 w)) = (a : K) • w := by
    rw [ht3w]
    dsimp [t2]
    have hf_t3w : f ((a : K) • w - (a : K) • u) = (a : K) := by
      simp [hf, hfu]
    rw [LinearMap.transvection.apply,
      show (-f) ((a : K) • w - (a : K) • u) = -(a : K) by simpa [hf_t3w]]
    simp [sub_eq_add_neg, smul_smul, mul_assoc, mul_comm, mul_left_comm]
  have hw_right : eR w = (a : K) • w := by
    dsimp [eR]
    rw [ht2w]
    dsimp [t1]
    simp [LinearMap.transvection.apply, hgw]
  have ht4u : t4 u = u := by
    dsimp [t4]
    simp [LinearMap.transvection.apply, hfu]
  have ht3u : t3 (t4 u) = u + ((((a : K)⁻¹) - 1 : K) • w) := by
    rw [ht4u]
    dsimp [t3]
    rw [LinearMap.transvection.apply]
    simp [hg, hgw, sub_eq_add_neg, smul_smul, mul_assoc, mul_left_comm, mul_comm]
  have ht2u :
      t2 (t3 (t4 u)) = ((a : K)⁻¹) • u + ((((a : K)⁻¹) - 1 : K) • w) := by
    rw [ht3u]
    dsimp [t2]
    have hf_t3u : f (u + ((((a : K)⁻¹) - 1 : K) • w) ) = ((a : K)⁻¹) - 1 := by
      simp [hf, hfu]
    rw [LinearMap.transvection.apply,
      show (-f) (u + ((((a : K)⁻¹) - 1 : K) • w)) = -(((a : K)⁻¹) - 1) by
        simpa [hf_t3u]]
    have hsmul :
        (-(((a : K)⁻¹) - 1) : K) • ((-1 : K) • u) = (((a : K)⁻¹) - 1 : K) • u := by
      rw [smul_smul]
      congr 1
      ring
    calc
      u + ((((a : K)⁻¹) - 1 : K) • w) + (-(((a : K)⁻¹) - 1) : K) • ((-1 : K) • u) =
          u + ((((a : K)⁻¹) - 1 : K) • w) + ((((a : K)⁻¹) - 1 : K) • u) := by
            rw [hsmul]
      _ = ((a : K)⁻¹) • u + ((((a : K)⁻¹) - 1 : K) • w) := by
        calc
          u + ((((a : K)⁻¹) - 1 : K) • w) + ((((a : K)⁻¹) - 1 : K) • u) =
          u + ((((a : K)⁻¹) - 1 : K) • u) + ((((a : K)⁻¹) - 1 : K) • w) := by
                abel
          _ = ((((1 : K) + (((a : K)⁻¹) - 1)) : K) • u) +
                ((((a : K)⁻¹) - 1 : K) • w) := by
                  rw [add_smul, one_smul]
          _ = ((a : K)⁻¹) • u + ((((a : K)⁻¹) - 1 : K) • w) := by
                congr 1
                ring
  have hu_right : eR u = ((a : K)⁻¹) • u := by
    dsimp [eR]
    rw [ht2u]
    dsimp [t1]
    have hg_t2u :
        g (((a : K)⁻¹) • u + ((((a : K)⁻¹) - 1 : K) • w)) = (a : K)⁻¹ := by
      simp [hg, hgw]
    rw [LinearMap.transvection.apply,
      show (-g) (((a : K)⁻¹) • u + ((((a : K)⁻¹) - 1 : K) • w)) = -((a : K)⁻¹) by
        simpa [hg_t2u]]
    calc
      ((a : K)⁻¹) • u + ((((a : K)⁻¹) - 1 : K) • w) +
          (-((a : K)⁻¹) : K) • ((((1 : K) - (a : K)) : K) • w) =
            ((a : K)⁻¹) • u +
              (((((a : K)⁻¹) - 1) + (-((a : K)⁻¹)) * (((1 : K) - (a : K)) : K)) : K) • w := by
                simpa [add_smul, smul_smul, add_assoc]
      _ = ((a : K)⁻¹) • u := by
        have hcoef :
            ((((a : K)⁻¹) - 1) + (-((a : K)⁻¹)) * (((1 : K) - (a : K)) : K) : K) = 0 := by
          field_simp [a.ne_zero]
          ring
        rw [hcoef, zero_smul, add_zero]
  have hleft :
      eL x = (((a : K) * f x) : K) • w + ((((a : K)⁻¹) * g x) : K) • u + z := by
    calc
      eL x = eL ((f x : K) • w + (g x : K) • u + z) := by
        conv_lhs => rw [hx]
      _ = (f x : K) • eL w + (g x : K) • eL u + eL z := by
        simp [map_add, map_smul]
      _ = (f x : K) • ((a : K) • w) + (g x : K) • (((a : K)⁻¹) • u) + z := by
        rw [hw_left, hu_left, hz_left]
      _ = (((a : K) * f x) : K) • w + ((((a : K)⁻¹) * g x) : K) • u + z := by
        simp [smul_smul, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm]
  have hright :
      eR x = (((a : K) * f x) : K) • w + ((((a : K)⁻¹) * g x) : K) • u + z := by
    calc
      eR x = eR ((f x : K) • w + (g x : K) • u + z) := by
        conv_lhs => rw [hx]
      _ = (f x : K) • eR w + (g x : K) • eR u + eR z := by
        simp [map_add, map_smul]
      _ = (f x : K) • ((a : K) • w) + (g x : K) • (((a : K)⁻¹) • u) + z := by
        rw [hw_right, hu_right, hz_right]
      _ = (((a : K) * f x) : K) • w + ((((a : K)⁻¹) * g x) : K) • u + z := by
        simp [smul_smul, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm]
  exact hleft.trans hright.symm
end Spinor
