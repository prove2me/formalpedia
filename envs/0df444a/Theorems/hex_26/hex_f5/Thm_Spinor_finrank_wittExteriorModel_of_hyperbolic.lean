-- Prove2me | Theorems.hex_26.hex_f5.Thm_Spinor_finrank_wittExteriorModel_of_hyperbolic
-- name    : Spinor.finrank_wittExteriorModel_of_hyperbolic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:24:26.390794+00:00
-- url     : https://prove2.me/theorems/26f54b4f-58b9-5616-b378-ccdeed9ef093
-- title:
--   Spinor: finrank witt Exterior Model of hyperbolic
-- statement:
--   In the explicit hyperbolic case, the canonical Witt model has dimension `2 ^ (dim V / 2)`.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2907-L2910
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2907-L2910

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable {Q : QuadraticForm K V} {W : Submodule K V}
variable [FiniteDimensional K V]

theorem Spinor.finrank_wittExteriorModel_of_hyperbolic (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace)) :
    Module.finrank K (WittExteriorModel (K := K) Q) = 2 ^ (Module.finrank K V / 2) := by sorry
