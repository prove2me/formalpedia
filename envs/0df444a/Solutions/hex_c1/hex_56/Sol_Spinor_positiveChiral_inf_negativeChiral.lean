-- Prove2me | solution 1 for Spinor.positiveChiral_inf_negativeChiral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:26:36.820898+00:00
-- url     : https://prove2.me/submissions/6ccd1bdc-1de8-4273-8de1-54230536ed3d

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_3d.hex_cc.Def_Spinor_SpinRep
import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Theorems.hex_1c.hex_88.Thm_Spinor_chiralSubmodule_isCompl

set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]
namespace Spinor
theorem _root_.solution :
    positiveChiral (R := R) (M := M) Q ⊓ negativeChiral (R := R) (M := M) Q = ⊥ :=
  (chiralSubmodule_isCompl (R := R) (M := M) Q).inf_eq_bot
end Spinor
