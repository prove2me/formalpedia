-- Prove2me | Theorems.hex_25.hex_e3.Thm_Spinor_positiveHalfSpinorSubmodule_map_spinRepresentation_eq_of_spinIsometryRepresentation_eq
-- name    : Spinor.positiveHalfSpinorSubmodule_map_spinRepresentation_eq_of_spinIsometryRepresentation_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:35:00.194451+00:00
-- url     : https://prove2.me/theorems/25e3fd34-fd77-55fd-b0e1-a93e8546e549
-- title:
--   Spinor: positive Half Spinor Submodule map spin Representation eq of spin Isometry Representation eq
-- statement:
--   If two spin elements induce the same isometry, their positive half-spin actions agree on all
--   projective subspaces.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2421-L2430
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2421-L2430

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Theorems.hex_3e.hex_30.Thm_QuadraticForm_IsMaximalTotallyIsotropic_map

set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V]
variable {Q : QuadraticForm K V}
variable [Invertible (2 : K)]

theorem Spinor.positiveHalfSpinorSubmodule_map_spinRepresentation_eq_of_spinIsometryRepresentation_eq
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex) {x y : spinGroup Q}
    (hxy : spinIsometryRepresentation (Q := Q) x = spinIsometryRepresentation (Q := Q) y)
    (L : Submodule K (positiveHalfSpinorModule (K := K) Q)) :
    L.map (positiveHalfSpinRepresentation (K := K) Q hQ hsplit x) =
      L.map (positiveHalfSpinRepresentation (K := K) Q hQ hsplit y) := by sorry
