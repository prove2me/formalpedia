-- Prove2me | Theorems.hex_20.hex_89.Thm_Spinor_HyperbolicPresentation_spinRepresentation_ne_one_of_coe_eq_algebraMap_of_ne_one
-- name    : Spinor.HyperbolicPresentation.spinRepresentation_ne_one_of_coe_eq_algebraMap_of_ne_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:30:59.11129+00:00
-- url     : https://prove2.me/theorems/2089dd17-596e-5e12-90b8-63c0a2c89f03
-- title:
--   Hyperbolic Presentation: spin Representation ne one of coe eq algebra Map of ne one
-- statement:
--   A nontrivial scalar spin element acts nontrivially in any finite-dimensional presented chosen
--   model.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L412-L424
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L412-L424

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Theorems.hex_6f.hex_0d.Thm_Spinor_spinRepresentation_ne_one_of_coe_eq_algebraMap_of_ne_one

set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
open Spinor.HyperbolicPresentation
variable {Q : QuadraticForm K V}
variable [Invertible (2 : K)]

theorem Spinor.HyperbolicPresentation.spinRepresentation_ne_one_of_coe_eq_algebraMap_of_ne_one [FiniteDimensional K V]
    (P : HyperbolicPresentation Q) (x : spinGroup Q) (r : K)
    (hx : (x : CliffordAlgebra Q) = algebraMap K (CliffordAlgebra Q) r) (hr : r ≠ 1) :
    P.spinRepresentation x ≠ 1 := by sorry
