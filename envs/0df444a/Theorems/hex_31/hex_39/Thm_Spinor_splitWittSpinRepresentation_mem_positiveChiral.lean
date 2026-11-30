-- Prove2me | Theorems.hex_31.hex_39.Thm_Spinor_splitWittSpinRepresentation_mem_positiveChiral
-- name    : Spinor.splitWittSpinRepresentation_mem_positiveChiral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:31:49.069627+00:00
-- url     : https://prove2.me/theorems/31397198-7918-546d-9b56-953be9c2720e
-- title:
--   Spinor: split Witt Spin Representation mem positive Chiral
-- statement:
--   The split-rank canonical Witt-model spin action preserves the positive-chiral half.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2183-L2190
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2183-L2190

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

theorem Spinor.splitWittSpinRepresentation_mem_positiveChiral (Q : QuadraticForm K V)
    (hQ : Q.Nondegenerate) (hsplit : Module.finrank K V = 2 * Q.wittIndex)
    {g : spinGroup Q} {x : WittExteriorModel (K := K) Q}
    (hx : x ∈ positiveWittExterior (K := K) Q) :
    splitWittSpinRepresentation (K := K) Q hQ hsplit g x ∈ positiveWittExterior (K := K) Q := by sorry
