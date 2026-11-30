-- Prove2me | Theorems.hex_3e.hex_30.Thm_QuadraticForm_IsMaximalTotallyIsotropic_map
-- name    : QuadraticForm.IsMaximalTotallyIsotropic.map
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T05:54:52.369134+00:00
-- url     : https://prove2.me/theorems/3e30c478-c8a4-5a34-9d0d-a58b214aa371
-- title:
--   Is Maximal Totally Isotropic: map
-- statement:
--   The Is Maximal Totally Isotropic construction uses the map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Isotropic.lean#L95-L110
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Isotropic.lean#L95-L110

import Definitions.hex_79.hex_8a.Def_Spinor_Notation
import Definitions.hex_13.hex_58.Def_Spinor_Isotropic
set_option autoImplicit false
open QuadraticForm
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]

theorem QuadraticForm.IsMaximalTotallyIsotropic.map {Q : QuadraticForm R M} {W : Submodule R M}
    {M' : Type*} [AddCommGroup M'] [Module R M'] {Q' : QuadraticForm R M'}
    (hW : Q.IsMaximalTotallyIsotropic W) (e : Q.IsometryEquiv Q') :
    Q'.IsMaximalTotallyIsotropic (W.map e.toLinearMap) := by sorry
