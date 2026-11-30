-- Prove2me | Theorems.hex_47.hex_75.Thm_Spinor_finrank_isotropicExteriorModel_of_hyperbolic
-- name    : Spinor.finrank_isotropicExteriorModel_of_hyperbolic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:24:18.026377+00:00
-- url     : https://prove2.me/theorems/4775422f-d14d-57f4-b770-bf24397e86f6
-- title:
--   Spinor: finrank isotropic Exterior Model of hyperbolic
-- statement:
--   In the explicit hyperbolic case, the chosen `⋀W` model has the expected spinor dimension.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2820-L2825
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2820-L2825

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

theorem Spinor.finrank_isotropicExteriorModel_of_hyperbolic
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K W)) :
    Module.finrank K (IsotropicExteriorModel (K := K) W) = 2 ^ (Module.finrank K V / 2) := by sorry
