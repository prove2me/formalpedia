-- Prove2me | Theorems.hex_48.hex_7f.Thm_P2M_RH_P2M_PositivityTheory_Rg_Sw_HSt_toBlocks___mul__6dc5bb55ee71_8adaf02033aba62b
-- name    : P2M_RH_P2M_PositivityTheory_Rg_Sw_HSt_toBlocks___mul__6dc5bb55ee71_8adaf02033aba62b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:49:08.092721+00:00
-- url     : https://prove2.me/theorems/487f74a9-e8bc-59c9-a5bb-e65a93b47d73
-- title:
--   P2 M RH P2 M Positivity Theory Rg Sw HSt to Blocks   mul  6dc5bb55ee71 8adaf02033aba62b: P2 M RH P2 M Positivity Theory Rg Sw HSt to Blocks   mul  6dc5bb55ee71 8adaf02033aba62b
-- statement:
--   The P2 M RH P2 M Positivity Theory Rg Sw HSt to Blocks   mul  6dc5bb55ee71 8adaf02033aba62b construction uses the P2 M RH P2 M Positivity Theory Rg Sw HSt to Blocks   mul  6dc5bb55ee71 8adaf02033aba62b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/InverseFirstBlockMulUnipotentDomain.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/InverseFirstBlockMulUnipotentDomain.lean#L20-L23

import Mathlib
import Definitions.hex_be.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_CapelliDeterminantRisingFactorial
import Definitions.hex_2e.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_AnalyticAtInverseFirstBlock
import Definitions.hex_31.hex_ab.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_SecondCayleyBlockMulInverseCayley
import Definitions.hex_b2.hex_4a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_ContDiffOnSecondCayleyBlockEntries
import Definitions.hex_32.hex_c6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_MultiplicityOneTestOperatorsAlt
import Definitions.hex_d3.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_InverseFirstBlockMulUnipotentDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology Set
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs
variable {n : ℕ}

theorem P2M_RH_P2M_PositivityTheory_Rg_Sw_HSt_toBlocks___mul__6dc5bb55ee71_8adaf02033aba62b (A B : M2 n) :
    (A * B).toBlocks₁₁ = A.toBlocks₁₁ * B.toBlocks₁₁ + A.toBlocks₁₂ * B.toBlocks₂₁ := by sorry

alias «PositivityTheory».«Rg».«Sw».«HSt».«toBlocks₁₁_mul'» := P2M_RH_P2M_PositivityTheory_Rg_Sw_HSt_toBlocks___mul__6dc5bb55ee71_8adaf02033aba62b
