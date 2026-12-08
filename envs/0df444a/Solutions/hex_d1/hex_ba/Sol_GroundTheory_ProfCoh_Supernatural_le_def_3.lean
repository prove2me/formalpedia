-- Prove2me | solution 3 for GroundTheory.ProfCoh.Supernatural.le_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:14:59.077547+00:00
-- url     : https://prove2.me/submissions/a7d3311f-0325-46e4-b247-7955b554331d

import Mathlib
import Definitions.hex_9f.hex_8c.Def_GroundTheory_ProfiniteCohomology_Supernatural
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open GroundTheory.ProfCoh.Supernatural
theorem solution {a b : Supernatural} : a ≤ b ↔ ∀ p, a.exp p ≤ b.exp p := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold a.exp; try unfold b.exp; first | rfl | simp_all | ring | omega | grind | aesop)
