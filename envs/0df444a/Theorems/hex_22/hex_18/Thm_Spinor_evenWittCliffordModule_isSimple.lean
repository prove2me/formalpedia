-- Prove2me | Theorems.hex_22.hex_18.Thm_Spinor_evenWittCliffordModule_isSimple
-- name    : Spinor.evenWittCliffordModule_isSimple
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:32:45.842817+00:00
-- url     : https://prove2.me/theorems/2218a1d0-188b-56b0-96d9-502bcf7426de
-- title:
--   Spinor: even Witt Clifford Module is Simple
-- statement:
--   The even half of the canonical Witt model is simple under the even Clifford action.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1725-L1730
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1725-L1730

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

theorem Spinor.evenWittCliffordModule_isSimple (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace)) :
    letI := evenWittCliffordModule (K := K) Q e
    IsSimpleModule (CliffordAlgebra.even Q) (evenWittExterior (K := K) Q) := by sorry
