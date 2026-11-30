-- Prove2me | Theorems.hex_2b.hex_45.Thm_Spinor_HyperbolicPresentation_negativeChiralSpinRepresentation_not_factor_through_isometry_of_kernel_witness
-- name    : Spinor.HyperbolicPresentation.negativeChiralSpinRepresentation_not_factor_through_isometry_of_kernel_witness
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:31:19.693828+00:00
-- url     : https://prove2.me/theorems/2b453311-8e19-5816-8f95-e0aa5f802624
-- title:
--   Hyperbolic Presentation: negative Chiral Spin Representation not factor through isometry of kernel witness
-- statement:
--   Any kernel witness with nontrivial action on the negative-chiral half obstructs factorization
--   through the ambient isometry representation.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L958-L974
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L958-L974

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
open Spinor.HyperbolicPresentation
variable {Q : QuadraticForm K V}
variable [Invertible (2 : K)]
variable [FiniteDimensional K V]
omit [FiniteDimensional K V]

theorem Spinor.HyperbolicPresentation.negativeChiralSpinRepresentation_not_factor_through_isometry_of_kernel_witness
    (P : HyperbolicPresentation Q) (x : spinGroup Q)
    (hker : spinIsometryRepresentation (Q := Q) x = 1)
    (hspin : P.negativeChiralSpinRepresentation x ≠ 1) :
    ¬ ∃ ρ : Q.IsometryEquiv Q →* Module.End K P.negativeChiralSpinorModule,
        P.negativeChiralSpinRepresentation = ρ.comp (spinIsometryRepresentation (Q := Q)) := by sorry
