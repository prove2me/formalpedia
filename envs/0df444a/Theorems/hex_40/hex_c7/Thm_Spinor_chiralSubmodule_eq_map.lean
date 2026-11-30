-- Prove2me | Theorems.hex_40.hex_c7.Thm_Spinor_chiralSubmodule_eq_map
-- name    : Spinor.chiralSubmodule_eq_map
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:17:57.496494+00:00
-- url     : https://prove2.me/theorems/40c7eb60-f8fe-5809-adbd-b433e961196e
-- title:
--   Spinor: chiral Submodule eq map
-- statement:
--   The Spinor construction uses the chiral Submodule eq map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Chiral.lean#L86-L90
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Chiral.lean#L86-L90

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_3d.hex_cc.Def_Spinor_SpinRep
import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Theorems.hex_3e.hex_30.Thm_QuadraticForm_IsMaximalTotallyIsotropic_map

set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]

theorem Spinor.chiralSubmodule_eq_map (i : ZMod 2) :
    chiralSubmodule (R := R) (M := M) Q i =
      (CliffordAlgebra.evenOdd Q i).map (CliffordAlgebra.equivExterior Q).toLinearMap := by sorry
