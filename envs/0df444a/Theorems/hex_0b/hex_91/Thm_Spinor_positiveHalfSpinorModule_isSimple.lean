-- Prove2me | Theorems.hex_0b.hex_91.Thm_Spinor_positiveHalfSpinorModule_isSimple
-- name    : Spinor.positiveHalfSpinorModule_isSimple
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:35:09.821991+00:00
-- url     : https://prove2.me/theorems/0b91d1ed-944f-5830-baee-118dcbb7e98b
-- title:
--   Spinor: positive Half Spinor Module is Simple
-- statement:
--   The canonical positive half-spin module is simple under the even Clifford algebra in split
--   rank.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2529-L2534
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2529-L2534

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
variable [FiniteDimensional K V]
variable {Q : QuadraticForm K V}
variable [Invertible (2 : K)]

theorem Spinor.positiveHalfSpinorModule_isSimple (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex) :
    letI := positiveHalfSpinorCliffordModule (K := K) Q hQ hsplit
    IsSimpleModule (CliffordAlgebra.even Q) (positiveHalfSpinorModule (K := K) Q) := by sorry
