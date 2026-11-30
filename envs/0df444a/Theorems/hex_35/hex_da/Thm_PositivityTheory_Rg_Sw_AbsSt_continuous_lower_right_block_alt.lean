-- Prove2me | Theorems.hex_35.hex_da.Thm_PositivityTheory_Rg_Sw_AbsSt_continuous_lower_right_block_alt
-- name    : PositivityTheory.Rg.Sw.AbsSt.continuous_lower_right_block_alt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:59:35.507892+00:00
-- url     : https://prove2.me/theorems/35dab13e-33de-55b6-bb2f-fa33b738cf5c
-- title:
--   Abs St: continuous lower right block alt
-- statement:
--   The Abs St construction uses the continuous lower right block alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/DifferentiableSecondCayleyBlockDilation.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/DifferentiableSecondCayleyBlockDilation.lean#L20-L23

import Mathlib
import Definitions.hex_ba.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_TwistedScalarSection
import Definitions.hex_8f.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_DifferentiableSecondCayleyBlockDilation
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

theorem PositivityTheory.Rg.Sw.AbsSt.continuous_lower_right_block_alt (n : ℕ) : Continuous (fun M : M2 n => M.toBlocks₂₂) := by sorry
