-- Prove2me | Theorems.hex_34.hex_d4.Thm_QuadraticForm_wittSubspace_isMaximalTotallyIsotropic
-- name    : QuadraticForm.wittSubspace_isMaximalTotallyIsotropic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T05:57:15.50762+00:00
-- url     : https://prove2.me/theorems/34d41086-74f1-5f24-9018-2951fe50ef34
-- title:
--   Quadratic Form: witt Subspace is Maximal Totally Isotropic
-- statement:
--   The Quadratic Form construction uses the witt Subspace is Maximal Totally Isotropic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/WittDecomp.lean#L143-L150
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/WittDecomp.lean#L143-L150

import Definitions.hex_13.hex_58.Def_Spinor_Isotropic
import Definitions.hex_2d.hex_ba.Def_Spinor_WittDecomp
set_option autoImplicit false
open QuadraticForm
open Classical
set_option linter.unusedSectionVars false
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem QuadraticForm.wittSubspace_isMaximalTotallyIsotropic (Q : QuadraticForm K V) :
    Q.IsMaximalTotallyIsotropic Q.wittSubspace := by sorry
