-- Prove2me | Theorems.hex_31.hex_84.Thm_Spinor_spinRepresentation_not_factor_through_isometry_of_coe_eq_algebraMap_of_ne_one
-- name    : Spinor.spinRepresentation_not_factor_through_isometry_of_coe_eq_algebraMap_of_ne_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:01:43.710866+00:00
-- url     : https://prove2.me/theorems/3184b573-a48e-5442-adb3-1cba6f0b3feb
-- title:
--   Spinor: spin Representation not factor through isometry of coe eq algebra Map of ne one
-- statement:
--   A nontrivial scalar spin element gives a concrete obstruction to factoring the spin
--   representation through the ambient isometry representation.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L880-L887
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L880-L887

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

theorem Spinor.spinRepresentation_not_factor_through_isometry_of_coe_eq_algebraMap_of_ne_one
    (x : spinGroup Q) (r : R)
    (hx : (x : CliffordAlgebra Q) = algebraMap R (CliffordAlgebra Q) r) (hr : r ≠ 1) :
    ¬ ∃ ρ : Q.IsometryEquiv Q →* Module.End R (SpinorModule (R := R) (M := M) Q),
        spinRepresentation Q = ρ.comp (spinIsometryRepresentation (Q := Q)) := by sorry
