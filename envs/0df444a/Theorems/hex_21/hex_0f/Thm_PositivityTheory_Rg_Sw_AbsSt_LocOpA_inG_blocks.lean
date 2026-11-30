-- Prove2me | Theorems.hex_21.hex_0f.Thm_PositivityTheory_Rg_Sw_AbsSt_LocOpA_inG_blocks
-- name    : PositivityTheory.Rg.Sw.AbsSt.LocOpA.inG_blocks
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:15:23.818301+00:00
-- url     : https://prove2.me/theorems/210f52e9-a9ae-5c8a-b045-ef0d2c931036
-- title:
--   Loc Op A: in G blocks
-- statement:
--   The Loc Op A construction uses the in G blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/LocOpA.lean#L19-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/LocOpA.lean#L19-L30

import Mathlib
import Definitions.hex_ba.hex_40.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_VacOut
import Definitions.hex_82.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_LocOpA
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

theorem PositivityTheory.Rg.Sw.AbsSt.LocOpA.inG_blocks {g : M2 n} (h : InG g) :
    -(g.toBlocks₂₁ᴴ * g.toBlocks₁₁) + g.toBlocks₁₁ᴴ * g.toBlocks₂₁ = 0 ∧
    -(g.toBlocks₂₁ᴴ * g.toBlocks₁₂) + g.toBlocks₁₁ᴴ * g.toBlocks₂₂ = 1 ∧
    -(g.toBlocks₂₂ᴴ * g.toBlocks₁₁) + g.toBlocks₁₂ᴴ * g.toBlocks₂₁ = -1 ∧
    -(g.toBlocks₂₂ᴴ * g.toBlocks₁₂) + g.toBlocks₁₂ᴴ * g.toBlocks₂₂ = 0 := by sorry
