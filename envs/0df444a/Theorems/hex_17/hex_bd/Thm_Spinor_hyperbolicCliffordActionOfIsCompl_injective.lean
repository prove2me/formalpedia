-- Prove2me | Theorems.hex_17.hex_bd.Thm_Spinor_hyperbolicCliffordActionOfIsCompl_injective
-- name    : Spinor.hyperbolicCliffordActionOfIsCompl_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:23:38.91049+00:00
-- url     : https://prove2.me/theorems/17bd4355-3a78-5010-9d40-c85cdc827b37
-- title:
--   Spinor: hyperbolic Clifford Action Of Is Compl injective
-- statement:
--   The split-data transported chosen-model Clifford action is faithful.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L761-L770
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L761-L770

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [Invertible (2 : K)]
variable {Q : QuadraticForm K V} {W : Submodule K V}
variable [FiniteDimensional K V]
variable {U : Submodule K V}

theorem Spinor.hyperbolicCliffordActionOfIsCompl_injective
    (hQ : Q.Nondegenerate) (hW : Q.IsTotallyIsotropic W)
    (hsplit : Module.finrank K V = 2 * Module.finrank K W) (hWU : IsCompl W U) :
    Function.Injective
      (hyperbolicCliffordActionOfIsCompl (K := K) (Q := Q) (W := W) (U := U)
        hQ hW hsplit hWU) := by sorry
