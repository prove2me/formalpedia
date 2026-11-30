-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.DF.dil_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:59:59.726476+00:00
-- url     : https://prove2.me/submissions/5785a5c3-0396-4bd9-8351-c5f1c85c0699

import Mathlib
import Definitions.hex_86.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_GaussPart
import Definitions.hex_7c.hex_49.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_BlocksRel
import Theorems.hex_08.hex_d7.Thm_PositivityTheory_Rg_Sw_AbsSt_DF_mR_one
import Theorems.hex_86.hex_f9.Thm_PositivityTheory_Rg_Sw_AbsSt_DF_ext_mR
import Theorems.hex_cc.hex_19.Thm_PositivityTheory_Rg_Sw_AbsSt_DF_dg_zero
import Theorems.hex_ed.hex_07.Thm_PositivityTheory_Rg_Sw_AbsSt_DF_isDil_iff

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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.DF
open PositivityTheory.Rg.Sw
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.AbsSt.DF
theorem _root_.solution {X : Fin n → ℝ} {a : ℝ → GR n} (ha : ∀ s, IsDil X s (a s)) : a 0 = 1 := by
  apply ext_mR
  rw [isDil_iff (ha _), mR_one, neg_zero, dg_zero, fromBlocks_one]
end PositivityTheory.Rg.Sw.AbsSt.DF
