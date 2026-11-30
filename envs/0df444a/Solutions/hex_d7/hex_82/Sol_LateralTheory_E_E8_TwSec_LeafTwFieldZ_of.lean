-- Prove2me | solution 1 for LateralTheory.E.E8.TwSec.LeafTwFieldZ_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:17:57.176183+00:00
-- url     : https://prove2.me/submissions/5a371a18-c5a3-46ba-9238-09c839e1af87

import Definitions.hex_5d.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwSecKillCut
import Definitions.hex_5a.hex_72.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwFieldZPf
import Theorems.hex_e0.hex_27.Thm_LateralTheory_E_E8_TwSec_FieldZ_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory.E.E8.TwSec
namespace LateralTheory.E.E8.TwSec
theorem _root_.solution : LeafTwFieldZ := by
  intro q _ j K hK ζ c h
  have : IsDomain K := hK.isDomain
  exact FieldZ.key j ζ c h
end LateralTheory.E.E8.TwSec
