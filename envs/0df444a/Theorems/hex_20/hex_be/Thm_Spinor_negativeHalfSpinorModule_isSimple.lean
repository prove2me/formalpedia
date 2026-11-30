-- Prove2me | Theorems.hex_20.hex_be.Thm_Spinor_negativeHalfSpinorModule_isSimple
-- name    : Spinor.negativeHalfSpinorModule_isSimple
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:35:10.545053+00:00
-- url     : https://prove2.me/theorems/20be1d94-9e76-5284-9d3e-b3ddc5fadab8
-- title:
--   Spinor: negative Half Spinor Module is Simple
-- statement:
--   In positive split rank, the canonical negative half-spin module is simple under the even
--   Clifford algebra.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2538-L2544
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2538-L2544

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

theorem Spinor.negativeHalfSpinorModule_isSimple (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex)
    (hW : 0 < Module.finrank K Q.wittSubspace) :
    letI := negativeHalfSpinorCliffordModule (K := K) Q hQ hsplit
    IsSimpleModule (CliffordAlgebra.even Q) (negativeHalfSpinorModule (K := K) Q) := by sorry
