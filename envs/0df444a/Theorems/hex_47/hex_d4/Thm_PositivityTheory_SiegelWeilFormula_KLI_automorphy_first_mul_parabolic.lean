-- Prove2me | Theorems.hex_47.hex_d4.Thm_PositivityTheory_SiegelWeilFormula_KLI_automorphy_first_mul_parabolic
-- name    : PositivityTheory.SiegelWeilFormula.KLI.automorphy_first_mul_parabolic
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:01:18.697754+00:00
-- url     : https://prove2.me/theorems/47d477b3-bf5d-51b2-8afe-c29aa61f9cc8
-- title:
--   KLI: automorphy first mul parabolic
-- statement:
--   The KLI construction uses the automorphy first mul parabolic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/ContinuousWeightFactorUnitary.lean#L155-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/ContinuousWeightFactorUnitary.lean#L155-L156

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

theorem PositivityTheory.SiegelWeilFormula.KLI.automorphy_first_mul_parabolic (M N : M2 n) (h : M.toBlocks₂₁ = 0) : u1 (M * N) = M.toBlocks₂₂ * u1 N := by sorry
