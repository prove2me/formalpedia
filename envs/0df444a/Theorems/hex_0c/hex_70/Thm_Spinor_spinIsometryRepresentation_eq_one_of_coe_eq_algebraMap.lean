-- Prove2me | Theorems.hex_0c.hex_70.Thm_Spinor_spinIsometryRepresentation_eq_one_of_coe_eq_algebraMap
-- name    : Spinor.spinIsometryRepresentation_eq_one_of_coe_eq_algebraMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:00:54.923142+00:00
-- url     : https://prove2.me/theorems/0c708bfe-65c8-57bb-93d1-d409ae4b467c
-- title:
--   Spinor: spin Isometry Representation eq one of coe eq algebra Map
-- statement:
--   Scalar spin elements act trivially on the ambient quadratic-form isometry representation.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L739-L745
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L739-L745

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

theorem Spinor.spinIsometryRepresentation_eq_one_of_coe_eq_algebraMap (x : spinGroup Q) (r : R)
    (hx : (x : CliffordAlgebra Q) = algebraMap R (CliffordAlgebra Q) r) :
    spinIsometryRepresentation (Q := Q) x = 1 := by sorry
