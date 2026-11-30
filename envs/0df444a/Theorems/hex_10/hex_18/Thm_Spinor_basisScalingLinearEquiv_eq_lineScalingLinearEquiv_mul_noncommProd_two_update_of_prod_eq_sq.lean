-- Prove2me | Theorems.hex_10.hex_18.Thm_Spinor_basisScalingLinearEquiv_eq_lineScalingLinearEquiv_mul_noncommProd_two_update_of_prod_eq_sq
-- name    : Spinor.basisScalingLinearEquiv_eq_lineScalingLinearEquiv_mul_noncommProd_two_update_of_prod_eq_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:02:24.055554+00:00
-- url     : https://prove2.me/theorems/10186024-981c-5ca1-8cf6-a45528456d73
-- title:
--   Spinor: basis Scaling Linear Equiv eq line Scaling Linear Equiv mul noncomm Prod two update of prod eq sq
-- statement:
--   If the total basis scaling is a square, split it as a square line scaling on a distinguished
--   basis line times a determinant-one diagonal factorization.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L3049-L3119
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L3049-L3119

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
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [Invertible (2 : K)]

theorem Spinor.basisScalingLinearEquiv_eq_lineScalingLinearEquiv_mul_noncommProd_two_update_of_prod_eq_sq
    (b : Module.Basis ι K W) (i : ι) (t : ι → Kˣ) (u : Kˣ)
    (hprod : (∏ j, t j) = u ^ 2) :
    basisScalingLinearEquiv (K := K) (W := W) b t =
      lineScalingLinearEquiv (f := b.coord i) (w := b i)
          (by simp [Module.Basis.coord_apply]) (u ^ 2) *
        (Finset.univ.erase i).noncommProd
          (fun j =>
            basisScalingLinearEquiv (K := K) (W := W) b
              (Function.update (Function.update (1 : ι → Kˣ) j (t j)) i (t j)⁻¹))
          (basisScalingLinearEquiv_two_update_pairwise (K := K) (W := W) (b := b) (i := i) (t := t)) := by sorry
