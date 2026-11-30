-- Prove2me | solution 1 for GlobalTheory.TorsionIntegral.norm_two_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T20:38:20.851797+00:00
-- url     : https://prove2.me/submissions/ee901384-fe59-46b9-9e1d-3cf148f6c359

import Mathlib
import Definitions.hex_89.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormAddOfLt
import Definitions.hex_6e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormXLeOneOfNsmulEqZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.TorsionIntegral
open IsUltrametricDist WeierstrassCurve
variable {K : Type} [NormedField K] [IsUltrametricDist K]
namespace GlobalTheory.TorsionIntegral
theorem _root_.solution : ‖(2 : K)‖ ≤ 1 := by
  simpa using IsUltrametricDist.norm_natCast_le_one K 2
end GlobalTheory.TorsionIntegral
