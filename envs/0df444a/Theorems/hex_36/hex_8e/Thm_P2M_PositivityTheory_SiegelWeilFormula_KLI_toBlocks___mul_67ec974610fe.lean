-- Prove2me | Theorems.hex_36.hex_8e.Thm_P2M_PositivityTheory_SiegelWeilFormula_KLI_toBlocks___mul_67ec974610fe
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KLI_toBlocks___mul_67ec974610fe
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:52:58.449549+00:00
-- url     : https://prove2.me/theorems/368e41c9-9683-5d3e-bfcd-246d5ebbd5fb
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KLI to Blocks   mul 67ec974610fe: P2 M Positivity Theory Siegel Weil Formula KLI to Blocks   mul 67ec974610fe
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KLI to Blocks   mul 67ec974610fe construction uses the P2 M Positivity Theory Siegel Weil Formula KLI to Blocks   mul 67ec974610fe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/MobJJDiag.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/MobJJDiag.lean#L23-L25

import Definitions.hex_d2.hex_86.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_ContinuousWeightFactorUnitary
import Definitions.hex_fc.hex_bc.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_MobJJDiag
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

theorem P2M_PositivityTheory_SiegelWeilFormula_KLI_toBlocks___mul_67ec974610fe (M N : M2 n) : (M * N).toBlocks₂₁ = M.toBlocks₂₁ * N.toBlocks₁₁ + M.toBlocks₂₂ * N.toBlocks₂₁ := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KLI».«toBlocks₂₁_mul» := P2M_PositivityTheory_SiegelWeilFormula_KLI_toBlocks___mul_67ec974610fe
