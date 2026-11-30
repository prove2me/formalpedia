-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_card_lowerIdx_filter_a0a03cdb191e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T18:19:43.657247+00:00
-- url     : https://prove2.me/submissions/21fd8a31-dea7-4ff1-99e0-4aeeaa57ffe1

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_24.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_SingleDecompIsHomDecomp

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset Filter Topology
namespace GroundTheory.Heights₂.Heights.TheoremB
theorem _root_.solution (d : IndexData) :
    (univ.filter (fun i : Fin d.N => i.val < d.j)).card = d.j := by
  have := d.j_lt_N
  rw [Fin.card_filter_val_lt]
  omega
end GroundTheory.Heights₂.Heights.TheoremB
