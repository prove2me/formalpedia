-- Prove2me | Theorems.hex_06.hex_0b.Thm_Spinor_splitIsotropicSubmodule_isMaximalTotallyIsotropic
-- name    : Spinor.splitIsotropicSubmodule_isMaximalTotallyIsotropic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:23:24.711768+00:00
-- url     : https://prove2.me/theorems/060b1e1e-d0ff-55ff-a71f-b94311a84853
-- title:
--   Spinor: split Isotropic Submodule is Maximal Totally Isotropic
-- statement:
--   The standard split factor `0 × W` realizes the full Witt index of `dualProd K W`.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2868-L2886
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2868-L2886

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

theorem Spinor.splitIsotropicSubmodule_isMaximalTotallyIsotropic (W : Submodule K V) :
    (QuadraticForm.dualProd K W).IsMaximalTotallyIsotropic
      (splitIsotropicSubmodule (K := K) (V := V) W) := by sorry
