-- Prove2me | Theorems.hex_15.hex_14.Thm_PositivityTheory_SiegelWeilFormula_KLI_inG_blocks
-- name    : PositivityTheory.SiegelWeilFormula.KLI.inG_blocks
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:30:40.149403+00:00
-- url     : https://prove2.me/theorems/15146011-c0e9-50a8-94dd-8a31b7fe2a85
-- title:
--   KLI: in G blocks
-- statement:
--   The KLI construction uses the in G blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/ContinuousWeightFactorUnitary.lean#L69-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/ContinuousWeightFactorUnitary.lean#L69-L81

import Definitions.hex_11.hex_7e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_LongWeylFunctional
import Definitions.hex_d2.hex_86.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_ContinuousWeightFactorUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open MeasureTheory PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KLI
variable {m n : ℕ}

theorem PositivityTheory.SiegelWeilFormula.KLI.inG_blocks {M : M2 n} (h : InG M) :
    M.toBlocks₁₁ᴴ * M.toBlocks₂₁ = M.toBlocks₂₁ᴴ * M.toBlocks₁₁ ∧
    M.toBlocks₁₁ᴴ * M.toBlocks₂₂ - M.toBlocks₂₁ᴴ * M.toBlocks₁₂ = 1 ∧
    M.toBlocks₁₂ᴴ * M.toBlocks₂₂ = M.toBlocks₂₂ᴴ * M.toBlocks₁₂ := by sorry
