-- Prove2me | Theorems.hex_05.hex_61.Thm_PositivityTheory_Rg_Sw_AbsSt_BasisPf_continuous_group_lower_right_block
-- name    : PositivityTheory.Rg.Sw.AbsSt.BasisPf.continuous_group_lower_right_block
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:53:23.525515+00:00
-- url     : https://prove2.me/theorems/05617ea7-6199-5ff9-aae4-20841f17fd9a
-- title:
--   Basis Pf: continuous group lower right block
-- statement:
--   The Basis Pf construction uses the continuous group lower right block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/BasisA.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/BasisA.lean#L27-L29

import Mathlib
import Definitions.hex_21.hex_e4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_FlatEq
import Definitions.hex_16.hex_0c.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_BasisA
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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.BasisPf
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.AbsSt.BasisPf.continuous_group_lower_right_block : Continuous (fun M : M2 n => M.toBlocks₂₂) := by sorry
