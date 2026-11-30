-- Prove2me | solution 1 for LateralTheory.DivDb.GradePf.adX_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:50:58.822259+00:00
-- url     : https://prove2.me/submissions/e6f09689-3691-4336-a570-47d7868c4458

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_8e.hex_3e.Def_Development_EtaleCohomology_DivisorCycles_GradePf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div Polynomial
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.GradePf
variable {C : Type} [Field C] {N n : ℕ}
namespace LateralTheory.DivDb.GradePf
theorem _root_.solution (X Y : Mat C N) : adX X Y = X * Y - Y * X := by
  simp [adX]
end LateralTheory.DivDb.GradePf
