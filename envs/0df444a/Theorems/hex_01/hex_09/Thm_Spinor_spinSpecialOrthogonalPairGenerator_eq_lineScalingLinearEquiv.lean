-- Prove2me | Theorems.hex_01.hex_09.Thm_Spinor_spinSpecialOrthogonalPairGenerator_eq_lineScalingLinearEquiv
-- name    : Spinor.spinSpecialOrthogonalPairGenerator_eq_lineScalingLinearEquiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:01:05.441336+00:00
-- url     : https://prove2.me/theorems/0109f7b5-8f0c-5b17-84dd-edbc01d5bbb2
-- title:
--   Spinor: spin Special Orthogonal Pair Generator eq line Scaling Linear Equiv
-- statement:
--   The pair generator built from two norm-`-1` vectors on a chosen split line is exactly the
--   transport of the corresponding square line scaling in `GL(W)`.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L3475-L3495
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L3475-L3495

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

theorem Spinor.spinSpecialOrthogonalPairGenerator_eq_lineScalingLinearEquiv
    (f : Module.Dual K W) (w : W) (hf : f w = 1) (a b : Kˣ) :
    spinSpecialOrthogonalPairGenerator (Q := QuadraticForm.dualProd K W)
        (-(((a : K)⁻¹) • f), (a : K) • w)
        (-(((b : K)⁻¹) • f), (b : K) • w)
        (by simp [QuadraticForm.dualProd, hf])
        (by simp [QuadraticForm.dualProd, hf]) =
      dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (lineScalingLinearEquiv (f := f) (w := w) hf ((a / b) ^ 2)) := by sorry
