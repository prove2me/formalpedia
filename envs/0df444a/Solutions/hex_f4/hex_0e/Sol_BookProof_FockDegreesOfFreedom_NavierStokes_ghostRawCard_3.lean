-- Prove2me | solution 3 for BookProof.FockDegreesOfFreedom.NavierStokes.ghostRawCard
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:14:54.70649+00:00
-- url     : https://prove2.me/submissions/e55fd9f0-54bb-4075-a342-ea1cfd111be9

-- Generated from ChapterFockDegreesOfFreedom.lean — theorem BookProof.FockDegreesOfFreedom.NavierStokes.ghostRawCard
import Mathlib
import Definitions.hex_2e.hex_6b.Def_ChapterFockDegreesOfFreedom
open BookProof.FockDegreesOfFreedom
open BookProof.FockDegreesOfFreedom.NavierStokes



open Fintype
theorem solution : Fintype.card GhostRaw = 3 + 1 := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Fintype.card; try unfold GhostRaw; first | rfl | omega | ring | norm_num | simp_all | grind)
