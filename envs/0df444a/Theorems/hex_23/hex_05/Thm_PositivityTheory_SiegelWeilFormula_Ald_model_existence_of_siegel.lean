-- Prove2me | Theorems.hex_23.hex_05.Thm_PositivityTheory_SiegelWeilFormula_Ald_model_existence_of_siegel
-- name    : PositivityTheory.SiegelWeilFormula.Ald.model_existence_of_siegel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:58:22.166961+00:00
-- url     : https://prove2.me/theorems/2305c629-05a3-554a-9549-4686ac3f5ba9
-- title:
--   Ald: model existence of siegel
-- statement:
--   The Ald construction uses the model existence of siegel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/ModelExistenceOfSiegel.lean#L8-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/ModelExistenceOfSiegel.lean#L8-L8

import Definitions.hex_0e.hex_81.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_ModelExistenceOfSiegelSmall
import Definitions.hex_f0.hex_87.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_SmallSTop
import Definitions.hex_06.hex_39.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_ModelExistenceOfSiegel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald

theorem PositivityTheory.SiegelWeilFormula.Ald.model_existence_of_siegel (hG : SiegelSmall) : ModelEx := by sorry
