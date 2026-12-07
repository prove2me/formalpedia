-- Prove2me | solution 2 for DeletionCode.DecoderExamples.crossing_transfer_uses_extension_bit
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:38:18.14949+00:00
-- url     : https://prove2.me/submissions/d5319031-6316-4cae-8987-519311b2f722

import Definitions.hex_e3.hex_30.Def_DeletionCode_ConcreteFill
import Definitions.hex_1e.hex_41.Def_DeletionCode_ConcreteStart
import Mathlib.Data.List.OfFn
import Definitions.hex_5e.hex_1c.Def_DeletionCode_DecoderExamples
set_option autoImplicit true
open DeletionCode DeletionCode.DecoderExamples
open Windows PartialWords
theorem solution :
    let result := HeaderRecovery.transferFinite 1 crossingHeader 5
      (fun _ : Fin 1 => true) false
    (result.1, List.ofFn result.2) = (5, [false]) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
