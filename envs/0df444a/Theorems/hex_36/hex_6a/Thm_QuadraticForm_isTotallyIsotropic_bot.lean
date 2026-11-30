-- Prove2me | Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
-- name    : QuadraticForm.isTotallyIsotropic_bot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T05:54:52.092633+00:00
-- url     : https://prove2.me/theorems/366a0956-a350-5f3c-b342-9dc49f7140d1
-- title:
--   Quadratic Form: is Totally Isotropic bot
-- statement:
--   The Quadratic Form construction uses the is Totally Isotropic bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Isotropic.lean#L45-L50
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Isotropic.lean#L45-L50

import Definitions.hex_79.hex_8a.Def_Spinor_Notation
import Definitions.hex_13.hex_58.Def_Spinor_Isotropic
set_option autoImplicit false
open QuadraticForm
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]

theorem QuadraticForm.isTotallyIsotropic_bot (Q : QuadraticForm R M) :
    Q.IsTotallyIsotropic (⊥ : Submodule R M) := by sorry
