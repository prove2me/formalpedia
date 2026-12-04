-- Prove2me | Theorems.hex_3b.hex_90.Thm_PositivityTheory_SiegelWeilFormula_KLI_inG_swap
-- name    : PositivityTheory.SiegelWeilFormula.KLI.inG_swap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:06:42.791158+00:00
-- url     : https://prove2.me/theorems/3b90b179-812d-5f9c-886c-8ae720284583
-- title:
--   KLI: in G swap
-- statement:
--   The KLI construction uses the in G swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/ContinuousWeightFactorUnitary.lean#L200-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/ContinuousWeightFactorUnitary.lean#L200-L210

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

theorem PositivityTheory.SiegelWeilFormula.KLI.inG_swap {M : M2 n} (h : InG M) : M * JJ n * Mᴴ = JJ n := by sorry
