-- Prove2me | solution 2 for DeletionCode.DecoderExamples.seed_lookup_finds_position
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:28:14.03341+00:00
-- url     : https://prove2.me/submissions/47a17d1e-8216-4743-81ad-760adac29e53

import Definitions.hex_e3.hex_30.Def_DeletionCode_ConcreteFill
import Definitions.hex_1e.hex_41.Def_DeletionCode_ConcreteStart
import Mathlib.Data.List.OfFn
import Definitions.hex_5e.hex_1c.Def_DeletionCode_DecoderExamples
set_option autoImplicit true
open DeletionCode DeletionCode.DecoderExamples
open Windows PartialWords
theorem solution :
    SeedLookup.lookup sampleWord 10 3 5 1 sampleSeed = some 2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
