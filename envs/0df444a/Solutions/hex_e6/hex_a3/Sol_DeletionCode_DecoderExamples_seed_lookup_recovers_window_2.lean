-- Prove2me | solution 2 for DeletionCode.DecoderExamples.seed_lookup_recovers_window
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:27:51.873626+00:00
-- url     : https://prove2.me/submissions/5d2f6583-1ef0-48c5-a1e6-d680ab8752cb

import Definitions.hex_e3.hex_30.Def_DeletionCode_ConcreteFill
import Definitions.hex_1e.hex_41.Def_DeletionCode_ConcreteStart
import Mathlib.Data.List.OfFn
import Definitions.hex_5e.hex_1c.Def_DeletionCode_DecoderExamples
set_option autoImplicit true
open DeletionCode DeletionCode.DecoderExamples
open Windows PartialWords
theorem solution :
    (SeedLookup.recoverWindow sampleWord 10 3 5 1 sampleSeed).map
      (fun bits => List.ofFn bits) = some [false, true, false, true, true] := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
