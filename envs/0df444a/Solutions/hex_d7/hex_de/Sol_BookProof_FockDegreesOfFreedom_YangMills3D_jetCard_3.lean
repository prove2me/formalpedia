-- Prove2me | solution 3 for BookProof.FockDegreesOfFreedom.YangMills3D.jetCard
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:12:48.763195+00:00
-- url     : https://prove2.me/submissions/a6efdda9-f3be-4724-ac93-52cdb44ede28

-- Generated from ChapterFockDegreesOfFreedom.lean — theorem BookProof.FockDegreesOfFreedom.YangMills3D.jetCard
import Mathlib
import Definitions.hex_2e.hex_6b.Def_ChapterFockDegreesOfFreedom
open BookProof.FockDegreesOfFreedom
open BookProof.FockDegreesOfFreedom.YangMills3D



open Fintype
theorem solution : Fintype.card Jet = 99 := by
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
  | (try unfold Fintype.card; try unfold Jet; first | rfl | omega | ring | norm_num | simp_all | grind)
