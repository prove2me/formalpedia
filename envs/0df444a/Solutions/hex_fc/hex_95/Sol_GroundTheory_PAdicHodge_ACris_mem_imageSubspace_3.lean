-- Prove2me | solution 3 for GroundTheory.PAdicHodge.ACris.mem_imageSubspace
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:55:07.360065+00:00
-- url     : https://prove2.me/submissions/1419db47-10bc-46f5-a0af-67bc34ce6495

import Mathlib
import Definitions.hex_bb.hex_4b.Def_GroundTheory_PAdicHodge_FundamentalSeqBCris
import Definitions.hex_fc.hex_94.Def_GroundTheory_PAdicHodge_FundamentalSeq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable (k : Type*) {B : Type*} (D E : Type*) [Field k] [CommRing B] [Algebra k B] [CommRing D]
  [CommRing E] [Algebra k D] [Algebra D E] [Algebra k E] [IsScalarTower k D E]
variable {k D E}
theorem solution {z : E} : z ∈ imageSubspace k D E ↔ z ∈ (algebraMap D E).range := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold imageSubspace; try unfold algebraMap; try unfold range; first | tauto | simp_all | grind | aesop)
