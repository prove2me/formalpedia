-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.LocOpA.weight_factor_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:28:32.204975+00:00
-- url     : https://prove2.me/submissions/25a9e1c5-41c1-4cb5-8216-6539699d255a

import Mathlib
import Definitions.hex_82.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_LocOpA
import Definitions.hex_69.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_LocOpB
import Theorems.hex_a5.hex_ac.Thm_PositivityTheory_Rg_Sw_AbsSt_LocOpA_det_mR_ne
import Theorems.hex_88.hex_3a.Thm_PositivityTheory_Rg_Sw_AbsSt_LocOpA_local_spherical_function_ne_zero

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
theorem _root_.solution (p q : ℕ) (e : ℤ) (g : GR n) : F0 p q e g ≠ 0 := by
  unfold F0
  exact mul_ne_zero (zpow_ne_zero _ (det_mR_ne g)) (local_spherical_function_ne_zero _ _ g)
end PositivityTheory.Rg.Sw.AbsSt.LocOpA
