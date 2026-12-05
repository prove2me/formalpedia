-- Prove2me | Theorems.hex_2e.hex_01.Thm_P2M_PositivityTheory_Rg_Sw_HSt_CR_toBlocks___mul__89683e68d649
-- name    : P2M_PositivityTheory_Rg_Sw_HSt_CR_toBlocks___mul__89683e68d649
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:51:12.548765+00:00
-- url     : https://prove2.me/theorems/2e01ef5c-3fcb-5dc3-be05-adbf47cfec90
-- title:
--   P2 M Positivity Theory Rg Sw HSt CR to Blocks   mul  89683e68d649: P2 M Positivity Theory Rg Sw HSt CR to Blocks   mul  89683e68d649
-- statement:
--   The P2 M Positivity Theory Rg Sw HSt CR to Blocks   mul  89683e68d649 construction uses the P2 M Positivity Theory Rg Sw HSt CR to Blocks   mul  89683e68d649 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/CauchyRiemannFacts.lean#L62-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/CauchyRiemannFacts.lean#L62-L65

import Definitions.hex_90.hex_43.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_HolomorphicSectionLoweringInvariant
import Definitions.hex_e8.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_CauchyRiemannFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.CR
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.HSt
variable {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem P2M_PositivityTheory_Rg_Sw_HSt_CR_toBlocks___mul__89683e68d649 (A B : M2 n) :
    (A * B).toBlocks₁₁ = A.toBlocks₁₁ * B.toBlocks₁₁ + A.toBlocks₁₂ * B.toBlocks₂₁ := by sorry

alias «PositivityTheory».«Rg».«Sw».«HSt».«CR».«toBlocks₁₁_mul'» := P2M_PositivityTheory_Rg_Sw_HSt_CR_toBlocks___mul__89683e68d649
