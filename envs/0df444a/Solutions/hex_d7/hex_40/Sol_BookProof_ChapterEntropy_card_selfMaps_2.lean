-- Prove2me | solution 2 for BookProof.ChapterEntropy.card_selfMaps
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:27:39.460484+00:00
-- url     : https://prove2.me/submissions/94903d37-5746-4dcc-84c0-61bb84a86782

-- Generated from ChapterEntropy.lean — theorem BookProof.ChapterEntropy.card_selfMaps
import Mathlib
import Definitions.hex_81.hex_8d.Def_ChapterEntropy
open BookProof.ChapterEntropy



open Filter Asymptotics
open scoped Topology
theorem solution (n : ℕ) : Fintype.card (Fin n → Fin n) = n ^ n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
