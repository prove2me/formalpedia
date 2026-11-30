-- Prove2me | solution 1 for GlobalTheory.HTW.Model.WC_isGreatest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:39:10.294869+00:00
-- url     : https://prove2.me/submissions/900568e4-e6b3-4577-a514-36b338038920

import Mathlib
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_29.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardTargetJumpsEqRank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HTW GlobalTheory.HTW.Model
namespace GlobalTheory.HTW.Model
theorem _root_.solution : IsGreatest (Set.range WC.sz) 500 :=
  ⟨⟨0, rfl⟩, by rintro _ ⟨i, rfl⟩; exact le_rfl⟩
end GlobalTheory.HTW.Model
