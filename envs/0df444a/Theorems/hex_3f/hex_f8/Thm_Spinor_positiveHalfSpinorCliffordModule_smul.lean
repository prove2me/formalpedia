-- Prove2me | Theorems.hex_3f.hex_f8.Thm_Spinor_positiveHalfSpinorCliffordModule_smul
-- name    : Spinor.positiveHalfSpinorCliffordModule_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:29:58.507408+00:00
-- url     : https://prove2.me/theorems/3ff8d610-e0fe-5a64-879a-1bfc3a9519b9
-- title:
--   Spinor: positive Half Spinor Clifford Module smul
-- statement:
--   The Spinor construction uses the positive Half Spinor Clifford Module smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2271-L2276
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2271-L2276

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

theorem Spinor.positiveHalfSpinorCliffordModule_smul (Q : QuadraticForm K V)
    (hQ : Q.Nondegenerate) (hsplit : Module.finrank K V = 2 * Q.wittIndex)
    (a : CliffordAlgebra.even Q) (x : positiveHalfSpinorModule (K := K) Q) :
    letI := positiveHalfSpinorCliffordModule (K := K) Q hQ hsplit
    a • x = positiveHalfSpinorCliffordAction (K := K) Q hQ hsplit a x := by sorry
