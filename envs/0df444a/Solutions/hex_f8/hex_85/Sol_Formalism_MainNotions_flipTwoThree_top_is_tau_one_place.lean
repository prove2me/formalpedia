-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.top_is_tau_one_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T07:09:57.67846+00:00
-- url     : https://prove2.me/submissions/8c94e844-ba6e-4b10-bad1-b53990df707a

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (D : D7) (τ : D.what₂.Tau) (h : IsTop D τ) :
    ∃ t : D.host.TT, (D.eTau τ : D.R.GG) = D.R.tau1 t := by
  unfold IsTop Host.topPlaces at h
  obtain ⟨t0, ht0, ht0e⟩ := Finset.mem_image.mp h
  exact ⟨⟨t0, ht0⟩, ht0e.symm⟩
end Formalism.MainNotions.flipTwoThree
