-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JT.jumps_of_dual_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:42:04.487613+00:00
-- url     : https://prove2.me/submissions/b7459727-940f-4c1c-8dd3-2f6db71136c9

import Definitions.hex_ac.hex_36.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_MemAnnih
import Definitions.hex_fd.hex_3c.Def_Formalism_WachLatticeTwists_HodgeTateChains_CorrectedHypothesisWConsequences
import Definitions.hex_62.hex_94.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_HZeroSplitAllPlaces

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JT
open Formalism.NG Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
namespace Formalism.RepresentationBoundsCohomology.JT
theorem _root_.solution : JumpsOfDualTwist := by
  intro J
  constructor
  · simp only [jumpsDualTwist, Multiset.mem_toFinset, Multiset.mem_map, not_iff_not]
    constructor
    · rintro ⟨u, hu, h⟩
      have : u = -1 := by omega
      exact this ▸ hu
    · intro h
      exact ⟨-1, h, by norm_num⟩
  · rw [Finset.nonempty_iff_ne_empty]
    simp [jumpsDualTwist]
end Formalism.RepresentationBoundsCohomology.JT
