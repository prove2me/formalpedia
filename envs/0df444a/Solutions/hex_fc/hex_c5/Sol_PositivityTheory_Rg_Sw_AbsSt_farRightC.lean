-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.farRightC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:54:58.648968+00:00
-- url     : https://prove2.me/submissions/0ec45d73-eb35-4fec-be5e-fc9c3b2617c2

import Mathlib
import Definitions.hex_08.hex_33.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_SplitMulAlt
import Definitions.hex_46.hex_85.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_FarRightCAlt
import Theorems.hex_8d.hex_b8.Thm_PositivityTheory_Rg_Sw_AbsSt_FarK_farId
import Theorems.hex_ee.hex_95.Thm_PositivityTheory_Rg_Sw_AbsSt_FarK_farHol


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
open scoped NNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
open PositivityTheory.Rg.Sw
namespace PositivityTheory.Rg.Sw.AbsSt
theorem _root_.solution : Iwa → CayleyBlocksInvertible → Mult → HolParam → FarRightC := by
  intro hI hD hM _hH m n ε c t p q e sL ρ hL G _ _ _ _ _ _ Pp Γ ι s₀ Ht sec I hG
  obtain ⟨σ, h1, h2, hmaj⟩ := FarK.farHol hI hM hD hL hG
  refine ⟨σ, h1, h2, ?_⟩
  intro _ _ ν κ N yy QQ M hν hκ hMid z hzr g i
  exact FarK.farId hD hL hG hν hκ hMid (hmaj z hzr) g (fun j => h2 (QQ j) g z hzr) i
end PositivityTheory.Rg.Sw.AbsSt
