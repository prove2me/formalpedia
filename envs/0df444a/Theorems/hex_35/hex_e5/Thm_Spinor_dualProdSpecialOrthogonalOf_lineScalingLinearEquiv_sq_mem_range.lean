-- Prove2me | Theorems.hex_35.hex_e5.Thm_Spinor_dualProdSpecialOrthogonalOf_lineScalingLinearEquiv_sq_mem_range
-- name    : Spinor.dualProdSpecialOrthogonalOf_lineScalingLinearEquiv_sq_mem_range
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:01:05.847465+00:00
-- url     : https://prove2.me/theorems/35e5d743-26c8-5e03-8050-92b542c9077b
-- title:
--   Spinor: dual Prod Special Orthogonal Of line Scaling Linear Equiv sq mem range
-- statement:
--   Every square line scaling on a chosen split line already lies in the ambient spin image.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L3498-L3526
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L3498-L3526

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

theorem Spinor.dualProdSpecialOrthogonalOf_lineScalingLinearEquiv_sq_mem_range
    (f : Module.Dual K W) (w : W) (hf : f w = 1) (t : Kˣ) :
    dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (lineScalingLinearEquiv (f := f) (w := w) hf (t ^ 2)) ∈
      MonoidHom.range
        (spinSpecialOrthogonalRepresentationFiniteDimensional (Q := QuadraticForm.dualProd K W)) := by sorry
