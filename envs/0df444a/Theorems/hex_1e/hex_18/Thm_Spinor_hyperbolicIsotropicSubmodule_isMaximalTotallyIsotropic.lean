-- Prove2me | Theorems.hex_1e.hex_18.Thm_Spinor_hyperbolicIsotropicSubmodule_isMaximalTotallyIsotropic
-- name    : Spinor.hyperbolicIsotropicSubmodule_isMaximalTotallyIsotropic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:24:21.157291+00:00
-- url     : https://prove2.me/theorems/1e185136-e517-5045-800d-c9702df65749
-- title:
--   Spinor: hyperbolic Isotropic Submodule is Maximal Totally Isotropic
-- statement:
--   An explicit hyperbolic presentation carries the standard split factor to a maximal isotropic
--   subspace of the ambient quadratic space.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2890-L2894
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2890-L2894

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
variable [Invertible (2 : K)]

theorem Spinor.hyperbolicIsotropicSubmodule_isMaximalTotallyIsotropic
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K W)) :
    Q.IsMaximalTotallyIsotropic (hyperbolicIsotropicSubmodule (K := K) (Q := Q) (W := W) e) := by sorry
