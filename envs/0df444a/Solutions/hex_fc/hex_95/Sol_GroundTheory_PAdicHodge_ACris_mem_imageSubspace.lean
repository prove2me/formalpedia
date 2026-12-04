-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.mem_imageSubspace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:31:31.490826+00:00
-- url     : https://prove2.me/submissions/ace952b9-208a-4488-9456-1ce9e3a5d29c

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
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {z : E} : z ∈ imageSubspace k D E ↔ z ∈ (algebraMap D E).range := by
  rw [imageSubspace, LinearMap.mem_range, RingHom.mem_range]
  rfl
end GroundTheory.PAdicHodge.ACris
