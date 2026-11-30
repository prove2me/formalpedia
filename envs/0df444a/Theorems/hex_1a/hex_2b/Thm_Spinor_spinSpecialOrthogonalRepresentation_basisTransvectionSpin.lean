-- Prove2me | Theorems.hex_1a.hex_2b.Thm_Spinor_spinSpecialOrthogonalRepresentation_basisTransvectionSpin
-- name    : Spinor.spinSpecialOrthogonalRepresentation_basisTransvectionSpin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:02:55.336107+00:00
-- url     : https://prove2.me/theorems/1a2b6a38-0e4e-58ae-8afe-db0955f98ca8
-- title:
--   Spinor: spin Special Orthogonal Representation basis Transvection Spin
-- statement:
--   The basis-transvection spin lift maps to the corresponding split-special-orthogonal Levi
--   transvection.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L4889-L4916
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L4889-L4916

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

theorem Spinor.spinSpecialOrthogonalRepresentation_basisTransvectionSpin
    {K W ι : Type*} [Field K] [AddCommGroup W] [Module K W] [Invertible (2 : K)]
    [FiniteDimensional K W] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K W) (t : Matrix.TransvectionStruct ι K) :
    spinSpecialOrthogonalRepresentationFiniteDimensional (Q := QuadraticForm.dualProd K W)
        (basisTransvectionSpin (K := K) (W := W) b t) =
      dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (basisTransvectionLinearEquiv (K := K) (W := W) b t) := by sorry
