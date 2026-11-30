-- Prove2me | Theorems.hex_05.hex_38.Thm_Spinor_oddWittCliffordModule_isSimple
-- name    : Spinor.oddWittCliffordModule_isSimple
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:32:46.193707+00:00
-- url     : https://prove2.me/theorems/05389286-2860-5bcc-84bf-a21647747096
-- title:
--   Spinor: odd Witt Clifford Module is Simple
-- statement:
--   For positive Witt index, the odd half of the canonical Witt model is simple under the even
--   Clifford action.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1734-L1740
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1734-L1740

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

theorem Spinor.oddWittCliffordModule_isSimple (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace))
    (hW : 0 < Module.finrank K Q.wittSubspace) :
    letI := oddWittCliffordModule (K := K) Q e
    IsSimpleModule (CliffordAlgebra.even Q) (oddWittExterior (K := K) Q) := by sorry
