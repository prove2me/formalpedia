-- Prove2me | Theorems.hex_2a.hex_15.Thm_Spinor_evenWittExterior_isCompl
-- name    : Spinor.evenWittExterior_isCompl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:16:49.080113+00:00
-- url     : https://prove2.me/theorems/2a15f2e4-e0da-5062-a2ca-df15c997d364
-- title:
--   Spinor: even Witt Exterior is Compl
-- statement:
--   The Spinor construction uses the even Witt Exterior is Compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L2479-L2481
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L2479-L2481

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
variable [FiniteDimensional K V]

theorem Spinor.evenWittExterior_isCompl (Q : QuadraticForm K V) :
    IsCompl (evenWittExterior (K := K) Q) (oddWittExterior (K := K) Q) := by sorry
