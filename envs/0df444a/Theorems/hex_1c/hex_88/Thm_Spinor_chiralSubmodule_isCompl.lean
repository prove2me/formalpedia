-- Prove2me | Theorems.hex_1c.hex_88.Thm_Spinor_chiralSubmodule_isCompl
-- name    : Spinor.chiralSubmodule_isCompl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:17:57.47373+00:00
-- url     : https://prove2.me/theorems/1c885151-dc05-565f-add6-bf644786f6dc
-- title:
--   Spinor: chiral Submodule is Compl
-- statement:
--   The Spinor construction uses the chiral Submodule is Compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Chiral.lean#L92-L101
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Chiral.lean#L92-L101

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_3d.hex_cc.Def_Spinor_SpinRep
import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]

theorem Spinor.chiralSubmodule_isCompl :
    IsCompl (positiveChiral (R := R) (M := M) Q) (negativeChiral (R := R) (M := M) Q) := by sorry
