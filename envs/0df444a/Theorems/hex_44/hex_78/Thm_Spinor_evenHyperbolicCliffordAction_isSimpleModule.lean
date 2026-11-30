-- Prove2me | Theorems.hex_44.hex_78.Thm_Spinor_evenHyperbolicCliffordAction_isSimpleModule
-- name    : Spinor.evenHyperbolicCliffordAction_isSimpleModule
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:23:29.950046+00:00
-- url     : https://prove2.me/theorems/447818ea-1162-5acf-bec0-0952f04622c1
-- title:
--   Spinor: even Hyperbolic Clifford Action is Simple Module
-- statement:
--   The chosen even half attached to an explicit hyperbolic presentation is simple under the even
--   Clifford action.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L508-L531
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L508-L531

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

theorem Spinor.evenHyperbolicCliffordAction_isSimpleModule [FiniteDimensional K V]
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K W)) :
    letI := evenHyperbolicCliffordModule (K := K) (Q := Q) (W := W) e
    IsSimpleModule (CliffordAlgebra.even Q) (evenExteriorSubmodule (K := K) W) := by sorry
