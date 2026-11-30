-- Prove2me | Theorems.hex_3d.hex_a2.Thm_Spinor_basisScalingLinearEquiv_eq_noncommProd_two_update_of_base
-- name    : Spinor.basisScalingLinearEquiv_eq_noncommProd_two_update_of_base
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:01:25.310867+00:00
-- url     : https://prove2.me/theorems/3da278cc-1835-522b-b770-878ce7a6b71c
-- title:
--   Spinor: basis Scaling Linear Equiv eq noncomm Prod two update of base
-- statement:
--   If the scaling on a distinguished basis line equals the inverse product of the remaining basis
--   scalings, then the whole basis scaling factors as the noncommutative product of the corresponding
--   canonical `2×2` determinant-one blocks.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L2927-L2955
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L2927-L2955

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

theorem Spinor.basisScalingLinearEquiv_eq_noncommProd_two_update_of_base
    (b : Module.Basis ι K W) (i : ι) (t : ι → Kˣ)
    (hbase : t i = (Finset.univ.erase i).prod fun j => (t j)⁻¹) :
    basisScalingLinearEquiv (K := K) (W := W) b t =
      (Finset.univ.erase i).noncommProd
        (fun j =>
          basisScalingLinearEquiv (K := K) (W := W) b
            (Function.update (Function.update (1 : ι → Kˣ) j (t j)) i (t j)⁻¹))
        (basisScalingLinearEquiv_two_update_pairwise (K := K) (W := W) (b := b) (i := i) (t := t)) := by sorry
