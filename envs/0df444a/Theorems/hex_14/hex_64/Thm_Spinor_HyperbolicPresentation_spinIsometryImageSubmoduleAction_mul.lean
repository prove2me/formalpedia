-- Prove2me | Theorems.hex_14.hex_64.Thm_Spinor_HyperbolicPresentation_spinIsometryImageSubmoduleAction_mul
-- name    : Spinor.HyperbolicPresentation.spinIsometryImageSubmoduleAction_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:32:08.734692+00:00
-- url     : https://prove2.me/theorems/14643969-a125-5ce9-afcf-7b5cbe894a2b
-- title:
--   Hyperbolic Presentation: spin Isometry Image Submodule Action mul
-- statement:
--   The Hyperbolic Presentation construction uses the spin Isometry Image Submodule Action mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L377-L398
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L377-L398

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

theorem Spinor.HyperbolicPresentation.spinIsometryImageSubmoduleAction_mul [FiniteDimensional K V]
    (P : HyperbolicPresentation Q)
    (g h : MonoidHom.range (spinIsometryRepresentation (Q := Q)))
    (L : Submodule K P.spinorModule) :
    P.spinIsometryImageSubmoduleAction (g * h) L =
      P.spinIsometryImageSubmoduleAction g (P.spinIsometryImageSubmoduleAction h L) := by sorry
