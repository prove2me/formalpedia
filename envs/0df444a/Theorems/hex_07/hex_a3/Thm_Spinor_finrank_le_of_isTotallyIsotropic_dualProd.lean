-- Prove2me | Theorems.hex_07.hex_a3.Thm_Spinor_finrank_le_of_isTotallyIsotropic_dualProd
-- name    : Spinor.finrank_le_of_isTotallyIsotropic_dualProd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:22:56.462136+00:00
-- url     : https://prove2.me/theorems/07a36371-a27b-5e42-a91f-a68fee58c596
-- title:
--   Spinor: finrank le of is Totally Isotropic dual Prod
-- statement:
--   Any totally isotropic subspace of `W* × W` has dimension at most `dim(W)`.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2774-L2803
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2774-L2803

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable {Q : QuadraticForm K V} {W : Submodule K V}
variable [Invertible (2 : K)]
variable [FiniteDimensional K V]

theorem Spinor.finrank_le_of_isTotallyIsotropic_dualProd
    {U : Submodule K (Module.Dual K W × W)}
    (hU : (QuadraticForm.dualProd K W).IsTotallyIsotropic U) :
    Module.finrank K U ≤ Module.finrank K W := by sorry
