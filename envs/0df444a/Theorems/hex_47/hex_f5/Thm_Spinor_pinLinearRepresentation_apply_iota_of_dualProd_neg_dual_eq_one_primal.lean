-- Prove2me | Theorems.hex_47.hex_f5.Thm_Spinor_pinLinearRepresentation_apply_iota_of_dualProd_neg_dual_eq_one_primal
-- name    : Spinor.pinLinearRepresentation_apply_iota_of_dualProd_neg_dual_eq_one_primal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:03:51.504037+00:00
-- url     : https://prove2.me/theorems/47f51dd8-9d97-568d-9b94-6644f82811e1
-- title:
--   Spinor: pin Linear Representation apply iota of dual Prod neg dual eq one primal
-- statement:
--   The split reflection attached to `(-f, w)` swaps the primal vector `(0, w)` with the dual
--   vector `(-f, 0)`.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L1253-L1262
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L1253-L1262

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
variable {K : Type*} [CommRing K]
variable {W : Type*} [AddCommGroup W] [Module K W]
variable [Invertible (2 : K)]

theorem Spinor.pinLinearRepresentation_apply_iota_of_dualProd_neg_dual_eq_one_primal
    (f : Module.Dual K W) (w : W) (hf : f w = 1) :
    pinLinearRepresentation (Q := QuadraticForm.dualProd K W)
        (pinIotaOfQuadraticEqNegOne (Q := QuadraticForm.dualProd K W) (-f, w)
          (by simp [QuadraticForm.dualProd, hf]))
        (0, w) =
      (-f, 0) := by sorry
