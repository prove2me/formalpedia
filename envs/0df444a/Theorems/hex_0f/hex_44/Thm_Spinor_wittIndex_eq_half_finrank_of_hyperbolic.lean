-- Prove2me | Theorems.hex_0f.hex_44.Thm_Spinor_wittIndex_eq_half_finrank_of_hyperbolic
-- name    : Spinor.wittIndex_eq_half_finrank_of_hyperbolic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:22:35.098823+00:00
-- url     : https://prove2.me/theorems/0f447506-8452-559f-ae63-27cd21e894dc
-- title:
--   Spinor: witt Index eq half finrank of hyperbolic
-- statement:
--   An explicitly hyperbolic quadratic space has Witt index `dim(V) / 2`.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2899-L2904
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2899-L2904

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

theorem Spinor.wittIndex_eq_half_finrank_of_hyperbolic (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace)) :
    Q.wittIndex = Module.finrank K V / 2 := by sorry
