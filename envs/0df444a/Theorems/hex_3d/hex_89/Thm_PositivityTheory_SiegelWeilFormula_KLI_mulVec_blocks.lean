-- Prove2me | Theorems.hex_3d.hex_89.Thm_PositivityTheory_SiegelWeilFormula_KLI_mulVec_blocks
-- name    : PositivityTheory.SiegelWeilFormula.KLI.mulVec_blocks
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:01:05.054052+00:00
-- url     : https://prove2.me/theorems/3d8908a9-8064-5659-8d0a-f644c6f0b6b1
-- title:
--   KLI: mul Vec blocks
-- statement:
--   The KLI construction uses the mul Vec blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/ContinuousWeightFactorUnitary.lean#L108-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/ContinuousWeightFactorUnitary.lean#L108-L112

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

theorem PositivityTheory.SiegelWeilFormula.KLI.mulVec_blocks (M : M2 n) (x y : Fin n → ℂ) :
    M *ᵥ Sum.elim x y = Sum.elim (M.toBlocks₁₁ *ᵥ x + M.toBlocks₁₂ *ᵥ y) (M.toBlocks₂₁ *ᵥ x + M.toBlocks₂₂ *ᵥ y) := by sorry
