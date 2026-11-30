-- Prove2me | solution 1 for LiCriterion.XiGrowth.cst_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:48:03.972933+00:00
-- url     : https://prove2.me/submissions/1c912159-335a-4f8a-a785-ca8793f80292

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_04.hex_a6.Def_Lc_LiCriterion_XiGrowth

set_option autoImplicit false
open LiCriterion LiCriterion.XiGrowth
open Complex Real Set Filter MeasureTheory HurwitzZeta
open scoped Topology
namespace LiCriterion.XiGrowth
theorem _root_.solution (p : ℝ) : 0 < cst p := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  unfold cst; positivity
end LiCriterion.XiGrowth
