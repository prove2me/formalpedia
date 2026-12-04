-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.mem_fixedSubspace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:31:23.876129+00:00
-- url     : https://prove2.me/submissions/9646182b-d14c-41e8-8b82-9aea38c17c92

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
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {φ : B →+* B} {hφ : ∀ q : k, φ (algebraMap k B q) = algebraMap k B q}
    {x : B} : x ∈ fixedSubspace φ hφ ↔ φ x = x :=
  Iff.rfl
end GroundTheory.PAdicHodge.ACris
