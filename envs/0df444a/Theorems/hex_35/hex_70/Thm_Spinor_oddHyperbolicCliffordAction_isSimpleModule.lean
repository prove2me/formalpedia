-- Prove2me | Theorems.hex_35.hex_70.Thm_Spinor_oddHyperbolicCliffordAction_isSimpleModule
-- name    : Spinor.oddHyperbolicCliffordAction_isSimpleModule
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:23:30.355663+00:00
-- url     : https://prove2.me/theorems/3570efe3-553c-552b-906b-7ee34420b480
-- title:
--   Spinor: odd Hyperbolic Clifford Action is Simple Module
-- statement:
--   For positive split rank, the chosen odd half attached to an explicit hyperbolic presentation is
--   simple under the even Clifford action.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L535-L559
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L535-L559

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

theorem Spinor.oddHyperbolicCliffordAction_isSimpleModule [FiniteDimensional K V]
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K W))
    (hW : 0 < Module.finrank K W) :
    letI := oddHyperbolicCliffordModule (K := K) (Q := Q) (W := W) e
    IsSimpleModule (CliffordAlgebra.even Q) (oddExteriorSubmodule (K := K) W) := by sorry
