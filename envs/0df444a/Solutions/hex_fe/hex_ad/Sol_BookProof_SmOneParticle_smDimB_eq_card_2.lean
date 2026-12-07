-- Prove2me | solution 2 for BookProof.SmOneParticle.smDimB_eq_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:26:06.195263+00:00
-- url     : https://prove2.me/submissions/29c017f9-3767-46ee-8ece-2eca84c8bb24

-- Generated from ChapterSmOneParticle.lean — theorem BookProof.SmOneParticle.smDimB_eq_card
import Mathlib
import Definitions.hex_0f.hex_b1.Def_ChapterSmOneParticle
open BookProof.SmOneParticle
theorem solution : smDimB = Fintype.card SmCoord := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
