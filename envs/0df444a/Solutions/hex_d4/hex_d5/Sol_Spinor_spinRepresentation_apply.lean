-- Prove2me | solution 1 for Spinor.spinRepresentation_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T05:58:32.613105+00:00
-- url     : https://prove2.me/submissions/1950afc6-13fb-414d-8f8f-6ee48e100cd3

import Definitions.hex_6b.hex_50.Def_Spinor_CliffordAction
import Definitions.hex_3d.hex_cc.Def_Spinor_SpinRep

set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]
namespace Spinor
theorem _root_.solution (x : spinGroup Q) :
    spinRepresentation Q x = cliffordAction Q x := rfl
end Spinor
