-- Prove2me | Theorems.hex_1c.hex_81.Thm_PI_IwaMeasEx_MH_pseudoMetrizable_AEf
-- name    : PI.IwaMeasEx.MH.pseudoMetrizable_AEf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:15:54.292376+00:00
-- url     : https://prove2.me/theorems/1c819100-986b-5c51-a5ec-e44cf8c918b2
-- title:
--   MH: pseudo Metrizable AEf
-- statement:
--   The MH construction uses the pseudo Metrizable AEf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/PseudoMetrizableAEf.lean#L98-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/PseudoMetrizableAEf.lean#L98-L103

import Definitions.hex_fa.hex_9c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_CharEqOneOfPreimage
import Definitions.hex_1a.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_EqSmulOfSub
import Definitions.hex_22.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_PseudoMetrizableAEf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.MH
open MeasureTheory Measure Topology Set Filter
open scoped ENNReal NNReal TensorProduct
open Formalism.MainNotions.S Formalism.L2.S.S7.GLOne
variable (I : AutInst)
attribute [local instance] AfT.tAf Nrm.topRing Nrm.t2 Nrm.mAf Nrm.borel_mAf MFI.locallyCompact_AEf

theorem PI.IwaMeasEx.MH.pseudoMetrizable_AEf : TopologicalSpace.PseudoMetrizableSpace (AEf I) := by sorry
