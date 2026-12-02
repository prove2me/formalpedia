-- Prove2me | solution 1 for DeGiorgi.localMoserBase_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:49:12.324806+00:00
-- url     : https://prove2.me/submissions/d257e26f-2cea-4e7d-b862-1308c98721d2

import Definitions.hex_2f.hex_45.Def_DeGiorgi_ScaledBallEstimates
import Definitions.hex_38.hex_9b.Def_DeGiorgi_WeakHarnack
import Definitions.hex_0f.hex_d3.Def_DeGiorgi_Support_IterationConstants
import Theorems.hex_ff.hex_e5.Thm_DeGiorgi_one_le_C_Moser


set_option autoImplicit false
noncomputable section
open DeGiorgi
namespace DeGiorgi
theorem _root_.solution (d : ℕ) [NeZero d] (hd : 2 < (d : ℝ)) :
    0 < localMoserBase d := by
  unfold localMoserBase
  refine mul_pos (mul_pos ?_ ?_) ?_
  · exact lt_of_lt_of_le zero_lt_one (one_le_C_Moser (d := d))
  · have hbase : 0 < (d : ℝ) - 1 := by
      nlinarith
    exact Real.rpow_pos_of_pos hbase _
  · exact Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) _
end DeGiorgi
