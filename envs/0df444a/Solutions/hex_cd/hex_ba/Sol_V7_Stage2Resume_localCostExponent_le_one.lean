-- Prove2me | solution 1 for V7.Stage2Resume.localCostExponent_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:28:16.716815+00:00
-- url     : https://prove2.me/submissions/9bda1191-1a5a-4c9a-b26b-bd52bbc3aacf

import Definitions.hex_4c.hex_0d.Def_V7_Proofs_Stage2_Controller
import Definitions.hex_c1.hex_02.Def_V7_Proofs_Stage2Resume_Positivity

set_option autoImplicit true
open V7
open V7.Stage2Resume
open scoped BigOperators
namespace V7.Stage2Resume
theorem _root_.solution {p : ℝ} (_hp : 1 < p) :
    localCostExponent p ≤ 1 := by
  unfold localCostExponent
  split_ifs with hp2
  · norm_num
  · have htwo : 2 < p := lt_of_not_ge hp2
    have hden : 0 < p + 2 := by linarith
    exact (div_le_one hden).2 (by linarith)
end V7.Stage2Resume
