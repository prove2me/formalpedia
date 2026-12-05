-- Prove2me | Theorems.hex_44.hex_b1.Thm_P2M_PositivityTheory_Rg_Sw_HSt_CR_toBlocks___mul__2493098fd22e
-- name    : P2M_PositivityTheory_Rg_Sw_HSt_CR_toBlocks___mul__2493098fd22e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:50:10.359215+00:00
-- url     : https://prove2.me/theorems/44b14848-0556-520d-b8e3-624ba45b8e94
-- title:
--   P2 M Positivity Theory Rg Sw HSt CR to Blocks   mul  2493098fd22e: P2 M Positivity Theory Rg Sw HSt CR to Blocks   mul  2493098fd22e
-- statement:
--   The P2 M Positivity Theory Rg Sw HSt CR to Blocks   mul  2493098fd22e construction uses the P2 M Positivity Theory Rg Sw HSt CR to Blocks   mul  2493098fd22e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/CauchyRiemannFacts.lean#L67-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/CauchyRiemannFacts.lean#L67-L70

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

theorem P2M_PositivityTheory_Rg_Sw_HSt_CR_toBlocks___mul__2493098fd22e (A B : M2 n) :
    (A * B).toBlocks₁₂ = A.toBlocks₁₁ * B.toBlocks₁₂ + A.toBlocks₁₂ * B.toBlocks₂₂ := by sorry

alias «PositivityTheory».«Rg».«Sw».«HSt».«CR».«toBlocks₁₂_mul'» := P2M_PositivityTheory_Rg_Sw_HSt_CR_toBlocks___mul__2493098fd22e
