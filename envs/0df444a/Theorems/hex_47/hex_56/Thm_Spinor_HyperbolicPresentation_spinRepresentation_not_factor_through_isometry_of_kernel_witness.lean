-- Prove2me | Theorems.hex_47.hex_56.Thm_Spinor_HyperbolicPresentation_spinRepresentation_not_factor_through_isometry_of_kernel_witness
-- name    : Spinor.HyperbolicPresentation.spinRepresentation_not_factor_through_isometry_of_kernel_witness
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:30:59.240243+00:00
-- url     : https://prove2.me/theorems/475644fd-ba0b-58c3-b943-2083476c94b6
-- title:
--   Hyperbolic Presentation: spin Representation not factor through isometry of kernel witness
-- statement:
--   Any kernel witness with nontrivial action on a presented chosen model obstructs factorization of
--   that presented spin representation through the ambient isometry representation.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L428-L443
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L428-L443

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Theorems.hex_f5.hex_85.Thm_Spinor_spinRepresentation_not_factor_through_isometry_of_kernel_witness

set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
open Spinor.HyperbolicPresentation
variable {Q : QuadraticForm K V}
variable [Invertible (2 : K)]

theorem Spinor.HyperbolicPresentation.spinRepresentation_not_factor_through_isometry_of_kernel_witness
    (P : HyperbolicPresentation Q) (x : spinGroup Q)
    (hker : spinIsometryRepresentation (Q := Q) x = 1) (hspin : P.spinRepresentation x ≠ 1) :
    ¬ ∃ ρ : Q.IsometryEquiv Q →* Module.End K P.spinorModule,
        P.spinRepresentation = ρ.comp (spinIsometryRepresentation (Q := Q)) := by sorry
