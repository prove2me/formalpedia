-- Prove2me | Theorems.hex_11.hex_4d.Thm_QuadraticForm_IsTotallyIsotropic_isOrtho
-- name    : QuadraticForm.IsTotallyIsotropic.isOrtho
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T05:55:33.680809+00:00
-- url     : https://prove2.me/theorems/114d9af4-272b-5b98-8036-c615e3741f45
-- title:
--   Is Totally Isotropic: is Ortho
-- statement:
--   The Is Totally Isotropic construction uses the is Ortho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Isotropic.lean#L67-L74
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Isotropic.lean#L67-L74

import Definitions.hex_79.hex_8a.Def_Spinor_Notation
import Definitions.hex_13.hex_58.Def_Spinor_Isotropic
set_option autoImplicit false
open QuadraticForm
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]

theorem QuadraticForm.IsTotallyIsotropic.isOrtho {Q : QuadraticForm R M} {W : Submodule R M}
    (hW : Q.IsTotallyIsotropic W) (x y : W) :
    Q.IsOrtho x y := by sorry
