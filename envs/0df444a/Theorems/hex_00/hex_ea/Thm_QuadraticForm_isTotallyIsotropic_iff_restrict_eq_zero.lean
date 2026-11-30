-- Prove2me | Theorems.hex_00.hex_ea.Thm_QuadraticForm_isTotallyIsotropic_iff_restrict_eq_zero
-- name    : QuadraticForm.isTotallyIsotropic_iff_restrict_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T05:55:56.624815+00:00
-- url     : https://prove2.me/theorems/00ea15c3-9161-518b-b14e-9e75017c0a0a
-- title:
--   Quadratic Form: is Totally Isotropic iff restrict eq zero
-- statement:
--   The Quadratic Form construction uses the is Totally Isotropic iff restrict eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Isotropic.lean#L58-L65
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Isotropic.lean#L58-L65

import Definitions.hex_79.hex_8a.Def_Spinor_Notation
import Definitions.hex_13.hex_58.Def_Spinor_Isotropic
set_option autoImplicit false
open QuadraticForm
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]

theorem QuadraticForm.isTotallyIsotropic_iff_restrict_eq_zero (Q : QuadraticForm R M) (W : Submodule R M) :
    Q.IsTotallyIsotropic W ↔ Q.restrict W = 0 := by sorry
