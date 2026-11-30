-- Prove2me | Theorems.hex_19.hex_75.Thm_Spinor_oddWittCliffordModule_smul
-- name    : Spinor.oddWittCliffordModule_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:29:05.94125+00:00
-- url     : https://prove2.me/theorems/1975e092-b5bf-5070-8f5f-2c61fda98318
-- title:
--   Spinor: odd Witt Clifford Module smul
-- statement:
--   The Spinor construction uses the odd Witt Clifford Module smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1683-L1687
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1683-L1687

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

theorem Spinor.oddWittCliffordModule_smul (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace))
    (a : CliffordAlgebra.even Q) (x : oddWittExterior (K := K) Q) :
    letI := oddWittCliffordModule (K := K) Q e
    a • x = oddWittCliffordAction (K := K) Q e a x := by sorry

attribute [defeq] Spinor.oddWittCliffordModule_smul
