-- Prove2me | solution 1 for V7.Stage4AboveTwoFinalTrial.primalState_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:23:05.750608+00:00
-- url     : https://prove2.me/submissions/4a56cad8-4dd8-4d51-8e68-cd638e402e85

import Definitions.hex_e8.hex_a5.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Coefficients
import Definitions.hex_6b.hex_b2.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Trajectory

set_option autoImplicit true
open V7 V7.Stage4AboveTwoFinalTrial
namespace V7.Stage4AboveTwoFinalTrial
theorem _root_.solution (p eta : ℝ) (n k : ℕ) (oracle : PairOracle d) :
    primalState p eta n oracle (k + 1) =
      let old := primalState p eta n oracle k
      let sNext := old.s - increment p eta n k • oracle.gradient old.x
      let vNext := aboveMirrorMap p sNext
      let xNext :=
        (weight p eta n k / weight p eta n (k + 1)) • old.x +
        (increment p eta n (k + 1) / weight p eta n (k + 1)) • vNext +
        (increment p eta n k / weight p eta n (k + 1)) • (vNext - old.v)
      ⟨sNext, vNext, xNext⟩ := rfl
end V7.Stage4AboveTwoFinalTrial
