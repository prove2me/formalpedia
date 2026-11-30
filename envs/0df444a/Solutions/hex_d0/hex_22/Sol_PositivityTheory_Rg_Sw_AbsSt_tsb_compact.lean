-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.tsb_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:37:37.869804+00:00
-- url     : https://prove2.me/submissions/de2fe8e4-31c4-4d88-9b58-6dbded90141a

import Mathlib
import Definitions.hex_ba.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_TwistedScalarSection
import Definitions.hex_8f.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_DifferentiableSecondCayleyBlockDilation
import Theorems.hex_13.hex_02.Thm_PositivityTheory_Rg_Sw_AbsSt_tsb_kSet_compact
import Theorems.hex_f8.hex_c9.Thm_PositivityTheory_Rg_Sw_AbsSt_tsb_kOf_cont
import Theorems.hex_47.hex_38.Thm_PositivityTheory_Rg_Sw_AbsSt_tsb_kOf_surj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
open PositivityTheory.Rg.Sw
namespace PositivityTheory.Rg.Sw.AbsSt
theorem _root_.solution (n : ℕ) : CompactSpace (KR n) := by
  have : CompactSpace (kSet n) := isCompact_iff_compactSpace.mp (tsb_kSet_compact n)
  exact ⟨by rw [← (tsb_kOf_surj n).range_eq]; exact isCompact_range (tsb_kOf_cont n)⟩
end PositivityTheory.Rg.Sw.AbsSt
