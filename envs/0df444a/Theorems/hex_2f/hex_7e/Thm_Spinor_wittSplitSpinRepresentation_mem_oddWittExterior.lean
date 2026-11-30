-- Prove2me | Theorems.hex_2f.hex_7e.Thm_Spinor_wittSplitSpinRepresentation_mem_oddWittExterior
-- name    : Spinor.wittSplitSpinRepresentation_mem_oddWittExterior
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:18:21.612251+00:00
-- url     : https://prove2.me/theorems/2f7e7506-0c78-5d2a-819f-f0872632958a
-- title:
--   Spinor: witt Split Spin Representation mem odd Witt Exterior
-- statement:
--   The Spinor construction uses the witt Split Spin Representation mem odd Witt Exterior property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L2501-L2505
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L2501-L2505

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
variable [Invertible (2 : K)]

theorem Spinor.wittSplitSpinRepresentation_mem_oddWittExterior (Q : QuadraticForm K V)
    {g : spinGroup (QuadraticForm.dualProd K Q.wittSubspace)}
    {x : WittExteriorModel (K := K) Q} (hx : x ∈ oddWittExterior (K := K) Q) :
    wittSplitSpinRepresentation (K := K) Q g x ∈ oddWittExterior (K := K) Q := by sorry
