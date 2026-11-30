-- Prove2me | solution 1 for NRR.NiceMV.reflect_eval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:55:09.72221+00:00
-- url     : https://prove2.me/submissions/602386ef-3497-4a03-93e6-4900db5d31a4

import Definitions.hex_23.hex_1f.Def_NRR_Multivalued_ZeroSet
import Definitions.hex_f0.hex_fc.Def_NRR_Multivalued_Operations

set_option autoImplicit true
open NRR
open NRR.NiceMV
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
namespace NRR.NiceMV
theorem _root_.solution
    (φ : NiceMV X) (x : X) (t : SignedInterval) :
    φ.reflect.eval x t =
      -φ.eval x (SignedInterval.neg t) := rfl
end NRR.NiceMV
