-- Prove2me | solution 1 for V7.Stage6StrictDeterministic.finite_output_fails_of_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:33:37.221402+00:00
-- url     : https://prove2.me/submissions/bf3cced0-78be-457b-a405-4ab7fe5c5144

import Definitions.hex_bd.hex_c4.Def_V7_Proofs_Stage6StrictDeterministic_HardInstance
import Definitions.hex_28.hex_ce.Def_V7_Proofs_Stage6StrictDeterministic_Indistinguishability
import Theorems.hex_75.hex_45.Thm_V7_Stage6StrictDeterministic_hardSlope_of_le


set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic
namespace V7.Stage6StrictDeterministic
theorem _root_.solution {method : StrictLocalMethod} {eps H : ℝ}
    (heps : 0 < eps) (heq : method.eps = eps)
    (trace : StrictTranscript) (N : ℕ)
    (hleft : method.output N trace 0 - method.x0 0 < H) :
    StrictFiniteOutputFails method (hardOracle eps method.x0 H) trace N := by
  change method.eps < |hardSlope eps H
    (method.output N trace 0 - method.x0 0)|
  rw [heq, hardSlope_of_le hleft.le, abs_neg,
    abs_of_pos (by linarith : 0 < 2 * eps)]
  linarith
end V7.Stage6StrictDeterministic
