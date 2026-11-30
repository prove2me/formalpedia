-- Prove2me | Theorems.hex_42.hex_92.Thm_Spinor_pinLinearRepresentation_det_of_quadratic_eq_neg_one
-- name    : Spinor.pinLinearRepresentation_det_of_quadratic_eq_neg_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:03:53.406002+00:00
-- url     : https://prove2.me/theorems/42929e35-0e7f-504a-b6bd-6a83527dd9b1
-- title:
--   Spinor: pin Linear Representation det of quadratic eq neg one
-- statement:
--   Over a finite-dimensional vector space, the ambient pin action of a norm-`-1` generator has
--   determinant `(-1)^(dim(V / Ka))`, where `Ka` is the span of that vector.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L1287-L1316
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L1287-L1316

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

theorem Spinor.pinLinearRepresentation_det_of_quadratic_eq_neg_one
    (a : V) (hq : Q a = -1) :
    LinearMap.det
        ((((pinLinearRepresentation (Q := Q)
            ⟨CliffordAlgebra.ι Q a, iota_mem_pinGroup_of_quadratic_eq_neg_one (Q := Q) a hq⟩) :
              V ≃ₗ[K] V) : V →ₗ[K] V)) =
      (-1 : K) ^ Module.finrank K (V ⧸ (K ∙ a)) := by sorry
