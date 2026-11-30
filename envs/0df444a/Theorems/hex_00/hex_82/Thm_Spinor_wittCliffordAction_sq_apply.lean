-- Prove2me | Theorems.hex_00.hex_82.Thm_Spinor_wittCliffordAction_sq_apply
-- name    : Spinor.wittCliffordAction_sq_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:29:05.633599+00:00
-- url     : https://prove2.me/theorems/008230c3-23fb-54af-b3c3-f60efd076446
-- title:
--   Spinor: witt Clifford Action sq apply
-- statement:
--   The transported Clifford action on the Witt model satisfies the Clifford relation on vectors.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1610-L1617
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1610-L1617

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

theorem Spinor.wittCliffordAction_sq_apply (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace))
    (v : V) (x : WittExteriorModel (K := K) Q) :
    wittCliffordAction (K := K) Q e (CliffordAlgebra.ι Q v)
        (wittCliffordAction (K := K) Q e (CliffordAlgebra.ι Q v) x) =
      Q v • x := by sorry
