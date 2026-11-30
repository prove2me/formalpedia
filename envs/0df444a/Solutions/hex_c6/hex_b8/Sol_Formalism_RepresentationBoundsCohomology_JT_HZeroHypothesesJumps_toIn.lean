-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JT.HZeroHypothesesJumps.toIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:50:52.092748+00:00
-- url     : https://prove2.me/submissions/2167f139-2dfd-4da8-800e-e9286780790a

import Definitions.hex_16.hex_4e.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_WachTwistSplitTheoremFromTorsionBound
import Definitions.hex_57.hex_6c.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_HZeroInvariantsKilled
import Definitions.hex_12.hex_fe.Def_Formalism_WachLatticeTwists_TorsionKernelSplitting_TorsionKernelProofs_SplitText
import Definitions.hex_54.hex_ef.Def_Formalism_WachLatticeTwists_TorsionKernelSplitting_TorsionKernelProofs_TheoremNFiveTopSplitOfSplit
import Definitions.hex_b5.hex_0a.Def_Formalism_WachLatticeTwists_TheoremNFiveSplit
import Definitions.hex_c9.hex_2a.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_TheoremNFiveTopSplitTb
import Theorems.hex_de.hex_e4.Thm_Formalism_RepresentationBoundsCohomology_JT_jumps_of_dual_twist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JT
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Formalism.RepresentationBoundsCohomology.JS
namespace Formalism.RepresentationBoundsCohomology.JT
namespace HZeroHypothesesJumps
theorem _root_.solution {ℓ : ℕ} [Fact ℓ.Prime] {D : InvariantsCohomologyData ℓ} {w : ℤ_[ℓ]ˣ} {m : ℕ} {J : Multiset ℤ}
    (h : HZeroHypothesesJumps D w m J) : HZeroHypotheses D w m (jumpsDualTwist J) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h
  exact ⟨a3, a4, a5, (jumps_of_dual_twist J).1.2 a1, (jumps_of_dual_twist J).2.2 a2, a6, a7, a8, a9, a10⟩
end HZeroHypothesesJumps
end Formalism.RepresentationBoundsCohomology.JT
