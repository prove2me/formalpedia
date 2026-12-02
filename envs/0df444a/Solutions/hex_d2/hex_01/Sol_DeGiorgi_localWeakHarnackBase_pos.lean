-- Prove2me | solution 1 for DeGiorgi.localWeakHarnackBase_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:51:01.817148+00:00
-- url     : https://prove2.me/submissions/e0420d46-8b4d-4ad4-a16f-b93f1aa79a05

import Definitions.hex_2f.hex_45.Def_DeGiorgi_ScaledBallEstimates
import Definitions.hex_38.hex_9b.Def_DeGiorgi_WeakHarnack
import Definitions.hex_0f.hex_d3.Def_DeGiorgi_Support_IterationConstants
import Theorems.hex_77.hex_72.Thm_DeGiorgi_one_le_C_weakHarnack_of


set_option autoImplicit false
noncomputable section
open DeGiorgi
namespace DeGiorgi
theorem _root_.solution (d : ℕ) [NeZero d] :
    0 < localWeakHarnackBase d := by
  unfold localWeakHarnackBase
  refine mul_pos ?_ ?_
  · exact lt_of_lt_of_le zero_lt_one (one_le_C_weakHarnack_of (d := d))
  · have hd_pos : 0 < (d : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
    exact Real.rpow_pos_of_pos hd_pos _
end DeGiorgi
