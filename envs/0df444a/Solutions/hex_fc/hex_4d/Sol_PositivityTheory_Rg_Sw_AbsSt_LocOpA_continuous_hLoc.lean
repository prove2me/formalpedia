-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.LocOpA.continuous_hLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:20:08.328782+00:00
-- url     : https://prove2.me/submissions/143cedb6-f4c2-47ab-9a48-26552f7911da

import Mathlib
import Definitions.hex_82.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_LocOpA
import Definitions.hex_69.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_LocOpB
import Theorems.hex_83.hex_2d.Thm_PositivityTheory_Rg_Sw_AbsSt_LocOpA_continuous_det_first_block
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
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
theorem _root_.solution : Continuous (fun g : GR n => hLoc g) := by
  unfold hLoc
  exact (continuous_det_first_block.norm.pow 2).inv₀ fun g =>
    (pow_pos (norm_pos_iff.2 (det_first_block_ne_zero_group (inG_of g))) 2).ne'
end PositivityTheory.Rg.Sw.AbsSt.LocOpA
