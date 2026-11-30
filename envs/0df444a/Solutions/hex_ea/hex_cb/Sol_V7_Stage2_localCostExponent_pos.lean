-- Prove2me | solution 1 for V7.Stage2.localCostExponent_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:42:34.720987+00:00
-- url     : https://prove2.me/submissions/89e9020b-f88a-4caa-8044-4c2b01cd3dc4

import Definitions.hex_04.hex_99.Def_V7_Proofs_Stage2_GuardSoundness
import Definitions.hex_a6.hex_54.Def_V7_Proofs_Stage2_Geometric

set_option autoImplicit true
open V7
open V7.Stage2
open scoped BigOperators
namespace V7.Stage2
theorem _root_.solution {p : ℝ} (hp : 1 < p) :
    0 < localCostExponent p := by
  unfold localCostExponent
  split_ifs with h
  · norm_num
  · have hp2 : 2 < p := lt_of_not_ge h
    exact div_pos (by linarith) (by linarith)
end V7.Stage2
