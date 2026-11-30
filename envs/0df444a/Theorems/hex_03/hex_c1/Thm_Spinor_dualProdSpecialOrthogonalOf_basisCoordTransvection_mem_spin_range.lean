-- Prove2me | Theorems.hex_03.hex_c1.Thm_Spinor_dualProdSpecialOrthogonalOf_basisCoordTransvection_mem_spin_range
-- name    : Spinor.dualProdSpecialOrthogonalOf_basisCoordTransvection_mem_spin_range
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:02:57.489908+00:00
-- url     : https://prove2.me/theorems/03c1b105-9cf1-5630-af7d-00a230d58d2a
-- title:
--   Spinor: dual Prod Special Orthogonal Of basis Coord Transvection mem spin range
-- statement:
--   Transvections supported on two basis lines lie in the spin image. This form is convenient for
--   the four-transvection diagonal block factorization.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L4934-L4954
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L4934-L4954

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

theorem Spinor.dualProdSpecialOrthogonalOf_basisCoordTransvection_mem_spin_range
    {K W ι : Type*} [Field K] [AddCommGroup W] [Module K W] [Invertible (2 : K)]
    [FiniteDimensional K W] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K W) {i j : ι} (hij : i ≠ j) (c : K) :
    dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (LinearEquiv.transvection (f := -(b.coord j)) (v := c • b i)
          (by simp [Module.Basis.coord_apply, Module.Basis.repr_self_apply, hij])) ∈
      MonoidHom.range
        (spinSpecialOrthogonalRepresentationFiniteDimensional
          (Q := QuadraticForm.dualProd K W)) := by sorry
