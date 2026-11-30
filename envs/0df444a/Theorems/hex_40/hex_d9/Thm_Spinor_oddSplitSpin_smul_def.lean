-- Prove2me | Theorems.hex_40.hex_d9.Thm_Spinor_oddSplitSpin_smul_def
-- name    : Spinor.oddSplitSpin_smul_def
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:16:49.437523+00:00
-- url     : https://prove2.me/theorems/40d9b804-0a09-5200-90fd-ee171ca85b77
-- title:
--   Spinor: odd Split Spin smul def
-- statement:
--   The Spinor construction uses the odd Split Spin smul def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L2429-L2432
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L2429-L2432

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
variable [Invertible (2 : K)]

theorem Spinor.oddSplitSpin_smul_def (W : Submodule K V)
    (g : spinGroup (QuadraticForm.dualProd K W))
    (x : oddExteriorSubmodule (K := K) W) :
    g • x = oddSplitSpinRepresentation (K := K) W g x := by sorry

attribute [defeq] Spinor.oddSplitSpin_smul_def
