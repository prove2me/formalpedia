-- Prove2me | Theorems.hex_45.hex_c7.Thm_GlobalTheory_Core_Diag_oneOn_singleton_of_siegelWeil_of_stepChoice
-- name    : GlobalTheory.Core.Diag.oneOn_singleton_of_siegelWeil_of_stepChoice
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T06:49:58.208122+00:00
-- url     : https://prove2.me/theorems/45c7fe36-5ea3-5e8b-ab8d-8435ccd0a446
-- title:
--   Diag: one On singleton of siegel Weil of step Choice
-- statement:
--   The Diag construction uses the one On singleton of siegel Weil of step Choice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/OneOnSingletonOfSiegelWeil.lean#L13-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/OneOnSingletonOfSiegelWeil.lean#L13-L26

import Mathlib
import Definitions.hex_88.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowsPos
import Definitions.hex_18.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BDataOf
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_99.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SwxsOfSiegelWeil
import Definitions.hex_13.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EqualWordsNonGenericEstimatesChainStatement
import Definitions.hex_30.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormalCountLineIntegralitySeparationStatement
import Definitions.hex_a7.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RowGen1POfConstantsAndPoints
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OneOnSingletonOfRows
import Definitions.hex_f4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OneOnSingletonOfSiegelWeil
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Diag

theorem GlobalTheory.Core.Diag.oneOn_singleton_of_siegelWeil_of_stepChoice :
    HeckeCharacterZeroLocus.SiegelWeilU.SiegelWeilUnitaryConvergent → Formalism.L2.SG.NGAnalytic.StepChoiceConstantsC →
      Formalism.L2.SG.Pf.BDat.StepThmBG → Formalism.L2.SG.RowsPos.RowNGP →
      ∀ c : ℝ, GlobalTheory.Core.Diag.OneOn {c} true ∧ GlobalTheory.Core.Diag.OneOn {c} false := by sorry
