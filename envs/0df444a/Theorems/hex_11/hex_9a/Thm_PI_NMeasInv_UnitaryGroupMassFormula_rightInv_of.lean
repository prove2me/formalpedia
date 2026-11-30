-- Prove2me | Theorems.hex_11.hex_9a.Thm_PI_NMeasInv_UnitaryGroupMassFormula_rightInv_of
-- name    : PI.NMeasInv.UnitaryGroupMassFormula.rightInv_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T08:14:51.968515+00:00
-- url     : https://prove2.me/theorems/119a0ac9-f7c3-581c-a366-ffcd2ea80ed0
-- title:
--   Unitary Group Mass Formula: right Inv of
-- statement:
--   The Unitary Group Mass Formula construction uses the right Inv of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MeasureInverseContraction/Development.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MeasureInverseContraction/Development.lean#L32-L36

import Mathlib
import Definitions.hex_d4.hex_df.Def_Formalism_PeriodIntegrals_NMeasInv
import Definitions.hex_ae.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MeasureInverseContraction_RightInvOfContract
import Definitions.hex_b4.hex_9f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MeasureDecomposition_ContinuousUMatApply
import Definitions.hex_2e.hex_8d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MeasureDecomposition_HaarSub
import Definitions.hex_a2.hex_9c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MeasureDecomposition_ModOne
import Definitions.hex_76.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MeasureDecomposition_InstLeftInvMuInf
import Definitions.hex_8e.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MeasureDecomposition_InstAll
import Definitions.hex_df.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MeasureInverseContraction_Development
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField
open PI PI.NMeasInv PI.NMeasInv.UnitaryGroupMassFormula

theorem PI.NMeasInv.UnitaryGroupMassFormula.rightInv_of (hC : Contract) : RightInv := by sorry
