-- Prove2me | Theorems.hex_04.hex_4c.Thm_QuadraticForm_isMaximalTotallyIsotropic_of_finrank_eq_wittIndex
-- name    : QuadraticForm.isMaximalTotallyIsotropic_of_finrank_eq_wittIndex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T05:57:15.567926+00:00
-- url     : https://prove2.me/theorems/044ce546-e6ae-5e16-b1a5-115344219dfc
-- title:
--   Quadratic Form: is Maximal Totally Isotropic of finrank eq witt Index
-- statement:
--   The Quadratic Form construction uses the is Maximal Totally Isotropic of finrank eq witt Index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/WittDecomp.lean#L115-L124
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/WittDecomp.lean#L115-L124

import Definitions.hex_13.hex_58.Def_Spinor_Isotropic
import Definitions.hex_2d.hex_ba.Def_Spinor_WittDecomp
set_option autoImplicit false
open QuadraticForm
open Classical
set_option linter.unusedSectionVars false
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem QuadraticForm.isMaximalTotallyIsotropic_of_finrank_eq_wittIndex {Q : QuadraticForm K V}
    {W : Submodule K V} (hW : Q.IsTotallyIsotropic W)
    (hWdim : Module.finrank K W = Q.wittIndex) :
    Q.IsMaximalTotallyIsotropic W := by sorry
