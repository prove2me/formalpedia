-- Prove2me | Theorems.hex_46.hex_c2.Thm_Spinor_splitWittCliffordModule_isSimple
-- name    : Spinor.splitWittCliffordModule_isSimple
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:31:42.604512+00:00
-- url     : https://prove2.me/theorems/46c2edd9-f5e1-5af2-b9f0-f831bc18a15a
-- title:
--   Spinor: split Witt Clifford Module is Simple
-- statement:
--   The split-rank canonical Witt-model Clifford module is simple.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1974-L1979
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1974-L1979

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

theorem Spinor.splitWittCliffordModule_isSimple (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex) :
    letI := splitWittCliffordModule (K := K) Q hQ hsplit
    IsSimpleModule (CliffordAlgebra Q) (WittExteriorModel (K := K) Q) := by sorry
