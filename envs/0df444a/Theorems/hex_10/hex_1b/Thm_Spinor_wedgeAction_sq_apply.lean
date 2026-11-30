-- Prove2me | Theorems.hex_10.hex_1b.Thm_Spinor_wedgeAction_sq_apply
-- name    : Spinor.wedgeAction_sq_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:16:53.418481+00:00
-- url     : https://prove2.me/theorems/101b6b19-7e7c-5214-a601-0dbe2e858477
-- title:
--   Spinor: wedge Action sq apply
-- statement:
--   The Spinor construction uses the wedge Action sq apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L267-L269
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L267-L269

import Definitions.hex_ff.hex_c1.Def_Spinor_Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
set_option autoImplicit false
open Spinor
open scoped DirectSum
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]

theorem Spinor.wedgeAction_sq_apply (W : Submodule K V) (w : W) (x : IsotropicExteriorModel (K := K) W) :
    wedgeAction (K := K) W w (wedgeAction (K := K) W w x) = 0 := by sorry
