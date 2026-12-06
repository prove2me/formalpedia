-- Prove2me | Theorems.hex_1d.hex_25.Thm_P2M_PositivityTheory_Rg_Sw_Glob_GaussH_toBlocks___mul_287987baea69
-- name    : P2M_PositivityTheory_Rg_Sw_Glob_GaussH_toBlocks___mul_287987baea69
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:42:49.709994+00:00
-- url     : https://prove2.me/theorems/1d259e27-f911-5372-8254-621dcf762e41
-- title:
--   P2 M Positivity Theory Rg Sw Glob Gauss H to Blocks   mul 287987baea69: P2 M Positivity Theory Rg Sw Glob Gauss H to Blocks   mul 287987baea69
-- statement:
--   The P2 M Positivity Theory Rg Sw Glob Gauss H to Blocks   mul 287987baea69 construction uses the P2 M Positivity Theory Rg Sw Glob Gauss H to Blocks   mul 287987baea69 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/GaussD.lean#L40-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/GaussD.lean#L40-L43

import Definitions.hex_42.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GaussC
import Definitions.hex_cf.hex_10.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GaussD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix ComplexOrder
open Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.GaussH
variable {n : ℕ}

theorem P2M_PositivityTheory_Rg_Sw_Glob_GaussH_toBlocks___mul_287987baea69 (M N : M2 n) : (M * N).toBlocks₁₁ = M.toBlocks₁₁ * N.toBlocks₁₁ + M.toBlocks₁₂ * N.toBlocks₂₁ := by sorry

alias «PositivityTheory».«Rg».«Sw».«Glob».«GaussH».«toBlocks₁₁_mul» := P2M_PositivityTheory_Rg_Sw_Glob_GaussH_toBlocks___mul_287987baea69
