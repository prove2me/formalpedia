-- Prove2me | Theorems.hex_0d.hex_fe.Thm_P2M_PositivityTheory_Rg_Sw_HSt_toBlocks___mul__6dc5bb55ee71
-- name    : P2M_PositivityTheory_Rg_Sw_HSt_toBlocks___mul__6dc5bb55ee71
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:50:29.085081+00:00
-- url     : https://prove2.me/theorems/0dfe0a9e-dd2d-562f-9af8-f38e9a792e0b
-- title:
--   P2 M Positivity Theory Rg Sw HSt to Blocks   mul  6dc5bb55ee71: P2 M Positivity Theory Rg Sw HSt to Blocks   mul  6dc5bb55ee71
-- statement:
--   The P2 M Positivity Theory Rg Sw HSt to Blocks   mul  6dc5bb55ee71 construction uses the P2 M Positivity Theory Rg Sw HSt to Blocks   mul  6dc5bb55ee71 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/CmiMulCm.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/CmiMulCm.lean#L15-L18

import Definitions.hex_7b.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_LocSec
import Definitions.hex_31.hex_ab.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_SecondCayleyBlockMulInverseCayley
import Definitions.hex_f9.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_RowsBlocks
import Definitions.hex_9e.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_CmiMulCm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}

theorem P2M_PositivityTheory_Rg_Sw_HSt_toBlocks___mul__6dc5bb55ee71 (A B : M2 n) :
    (A * B).toBlocks₁₁ = A.toBlocks₁₁ * B.toBlocks₁₁ + A.toBlocks₁₂ * B.toBlocks₂₁ := by sorry

alias «PositivityTheory».«Rg».«Sw».«HSt».«toBlocks₁₁_mul'» := P2M_PositivityTheory_Rg_Sw_HSt_toBlocks___mul__6dc5bb55ee71
