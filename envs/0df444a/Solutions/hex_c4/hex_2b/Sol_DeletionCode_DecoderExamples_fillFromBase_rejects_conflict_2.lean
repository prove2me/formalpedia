-- Prove2me | solution 2 for DeletionCode.DecoderExamples.fillFromBase_rejects_conflict
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:14:30.115655+00:00
-- url     : https://prove2.me/submissions/c253ddca-307f-48ff-8771-23ca5c4f35a2

import Definitions.hex_e3.hex_30.Def_DeletionCode_ConcreteFill
import Definitions.hex_1e.hex_41.Def_DeletionCode_ConcreteStart
import Mathlib.Data.List.OfFn
import Definitions.hex_5e.hex_1c.Def_DeletionCode_DecoderExamples
set_option autoImplicit true
open DeletionCode DeletionCode.DecoderExamples
open Windows PartialWords
theorem solution :
    (ConcreteFill.fillFromBase sampleWord 10 3 5
      (putBits sampleMemory 0 (fun _ : Fin 1 => true)) 5 0 1).isNone = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
