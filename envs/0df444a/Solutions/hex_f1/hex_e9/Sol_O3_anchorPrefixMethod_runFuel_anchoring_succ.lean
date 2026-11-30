-- Prove2me | solution 1 for O3.anchorPrefixMethod_runFuel_anchoring_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:30:40.837797+00:00
-- url     : https://prove2.me/submissions/14ea34d2-a0a6-4f93-8188-0d960971d888

import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_f1.hex_b7.Def_O3_Stage12AAnchorMachine

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution (oracle : PairOracle d)
    (input : MethodInput d) (f0 : ℝ) (g0 : Vec d) (G : ℝ)
    (fuel epoch : ℕ) (history : OracleTrace d) :
    let cfg := anchorPrefixConfig input f0 g0 G
    let D := anchorRadius cfg.G cfg.M₀ epoch
    let y := anchorProbePoint cfg.q cfg.x₀ cfg.g₀ cfg.G cfg.M₀ epoch
    (anchorPrefixMethod d).runFuel oracle (fuel + 1)
        (.anchoring input f0 g0 G epoch) history =
      (anchorPrefixMethod d).runFuel oracle fuel
        (if oracle.value y ≤ cfg.f₀ - cfg.G * D / 2 then
          .accepted input f0 g0 G epoch
        else
          .anchoring input f0 g0 G (epoch + 1))
        (history ++ [oracle.observe y]) := by
  rfl
end O3
