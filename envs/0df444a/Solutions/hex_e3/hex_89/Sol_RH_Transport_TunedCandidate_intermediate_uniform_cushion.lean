-- Prove2me | solution 1 for RH.Transport.TunedCandidate.intermediate_uniform_cushion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T23:17:11.768709+00:00
-- url     : https://prove2.me/submissions/2927bae4-820a-4262-b30f-fc2c5867787d

import Definitions.hex_76.hex_10.Def_Transport_LocalBounds
import Definitions.hex_97.hex_bb.Def_Transport_SupportedMass
import Definitions.hex_c1.hex_8d.Def_Transport_TunedCandidate
import Theorems.hex_7b.hex_c9.Thm_RH_Transport_TunedCandidate_intermediateExponent_le_corner
import Theorems.hex_4e.hex_f7.Thm_RH_Transport_TunedCandidate_intermediate_exceeds_cushion

set_option autoImplicit false
open RH RH.Transport RH.Transport.TunedCandidate
open RH.Transport.LocalBounds
noncomputable section
namespace RH.Transport.TunedCandidate
theorem _root_.solution {δ x : ℝ}
    (hd0 : 0 ≤ δ) (hd : δ ≤ 3 / 4) (hx : x ≤ 1 / 2) :
    intermediateExponent δ x < -cushion := by
  have hm := intermediateExponent_le_corner hd0 hd hx
  have hc := intermediate_exceeds_cushion
  dsimp [sideMargin] at hc
  linarith
end RH.Transport.TunedCandidate
