-- Prove2me | Theorems.hex_41.hex_c6.Thm_Spinor_dualProdLeviSpinorNormHom_surjective
-- name    : Spinor.dualProdLeviSpinorNormHom_surjective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:23:55.016235+00:00
-- url     : https://prove2.me/theorems/41c64d81-b54a-53e7-b5dc-f5dd319d5936
-- title:
--   Spinor: dual Prod Levi Spinor Norm Hom surjective
-- statement:
--   The split-Levi spinor-norm-facing character on the canonical split Levi is onto square
--   classes.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L1672-L1678
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L1672-L1678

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
variable [FiniteDimensional K V]
variable {U : Submodule K V}
omit [FiniteDimensional K V] [Invertible (2 : K)]

theorem Spinor.dualProdLeviSpinorNormHom_surjective
    {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K W) (i : ι) :
    Function.Surjective (dualProdLeviSpinorNormHom (K := K) (W := W)) := by sorry
