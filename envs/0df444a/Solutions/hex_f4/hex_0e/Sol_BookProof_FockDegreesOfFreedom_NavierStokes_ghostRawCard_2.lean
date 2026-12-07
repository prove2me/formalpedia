-- Prove2me | solution 2 for BookProof.FockDegreesOfFreedom.NavierStokes.ghostRawCard
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:26:06.845485+00:00
-- url     : https://prove2.me/submissions/8c54abdf-40f8-4956-8349-638de5f368ea

-- Generated from ChapterFockDegreesOfFreedom.lean — theorem BookProof.FockDegreesOfFreedom.NavierStokes.ghostRawCard
import Mathlib
import Definitions.hex_2e.hex_6b.Def_ChapterFockDegreesOfFreedom
open BookProof.FockDegreesOfFreedom
open BookProof.FockDegreesOfFreedom.NavierStokes



open Fintype
theorem solution : Fintype.card GhostRaw = 3 + 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
