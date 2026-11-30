-- Prove2me | Theorems.hex_0d.hex_b2.Thm_QuadraticForm_finrank_le_wittIndex
-- name    : QuadraticForm.finrank_le_wittIndex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T05:57:15.600501+00:00
-- url     : https://prove2.me/theorems/0db28aa0-c6ad-5f59-92eb-aed5b5413cb9
-- title:
--   Quadratic Form: finrank le witt Index
-- statement:
--   The Quadratic Form construction uses the finrank le witt Index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/WittDecomp.lean#L99-L113
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/WittDecomp.lean#L99-L113

import Definitions.hex_13.hex_58.Def_Spinor_Isotropic
import Definitions.hex_2d.hex_ba.Def_Spinor_WittDecomp
set_option autoImplicit false
open QuadraticForm
open Classical
set_option linter.unusedSectionVars false
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem QuadraticForm.finrank_le_wittIndex {Q : QuadraticForm K V} {W : Submodule K V}
    (hW : Q.IsTotallyIsotropic W) :
    Module.finrank K W ≤ Q.wittIndex := by sorry
