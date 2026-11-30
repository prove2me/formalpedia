-- Prove2me | Theorems.hex_00.hex_76.Thm_Spinor_spinSpecialOrthogonalPairGenerator_apply_dualProd_primal_transvection
-- name    : Spinor.spinSpecialOrthogonalPairGenerator_apply_dualProd_primal_transvection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:15:25.58767+00:00
-- url     : https://prove2.me/theorems/00765b39-c4d7-5d20-8299-ec48d5c5d5fb
-- title:
--   Spinor: spin Special Orthogonal Pair Generator apply dual Prod primal transvection
-- statement:
--   In the split hyperbolic form, the pair generator built from `(-(f + δ), w)` and `(-f, w)`
--   acts on the primal vector `(0, w)` by adding the dual correction `-δ`. This is the basic
--   hyperbolic transvection pattern used by the split-rank image theorems.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L3666-L3676
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L3666-L3676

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

theorem Spinor.spinSpecialOrthogonalPairGenerator_apply_dualProd_primal_transvection
    (f δ : Module.Dual K W) (w : W) (hf : f w = 1) (hδ : δ w = 0) :
    (spinSpecialOrthogonalPairGenerator (Q := QuadraticForm.dualProd K W)
        (-(f + δ), w) (-f, w)
        (by simp [QuadraticForm.dualProd, hf, hδ])
        (by simp [QuadraticForm.dualProd, hf])).1
        (0, w) =
      (-δ, w) := by sorry
