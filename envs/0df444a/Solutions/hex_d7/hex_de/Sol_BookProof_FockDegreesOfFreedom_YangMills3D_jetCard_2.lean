-- Prove2me | solution 2 for BookProof.FockDegreesOfFreedom.YangMills3D.jetCard
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:38.535424+00:00
-- url     : https://prove2.me/submissions/ccea2624-f12c-496c-81ce-77362de8f3e6

-- Generated from ChapterFockDegreesOfFreedom.lean — theorem BookProof.FockDegreesOfFreedom.YangMills3D.jetCard
import Mathlib
import Definitions.hex_2e.hex_6b.Def_ChapterFockDegreesOfFreedom
open BookProof.FockDegreesOfFreedom
open BookProof.FockDegreesOfFreedom.YangMills3D



open Fintype
theorem solution : Fintype.card Jet = 99 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
