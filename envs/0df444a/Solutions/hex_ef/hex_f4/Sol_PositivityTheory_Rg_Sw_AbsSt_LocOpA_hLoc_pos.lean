-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.LocOpA.hLoc_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:15:20.363135+00:00
-- url     : https://prove2.me/submissions/b78953fd-80c4-40d9-b21b-940035abaae5

import Mathlib
import Definitions.hex_82.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_LocOpA
import Definitions.hex_69.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_LocOpB
import Theorems.hex_d8.hex_c9.Thm_PositivityTheory_Rg_Sw_AbsSt_LocOpA_det_first_block_ne_zero_group
import Theorems.hex_06.hex_c1.Thm_PositivityTheory_Rg_Sw_AbsSt_LocOpA_inG_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology
open scoped NNReal ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.LocOpA
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.AbsSt.LocOpA
theorem _root_.solution (g : GR n) : 0 < hLoc g := by
  unfold hLoc
  exact inv_pos.2 (pow_pos (norm_pos_iff.2 (det_first_block_ne_zero_group (inG_of g))) 2)
end PositivityTheory.Rg.Sw.AbsSt.LocOpA
