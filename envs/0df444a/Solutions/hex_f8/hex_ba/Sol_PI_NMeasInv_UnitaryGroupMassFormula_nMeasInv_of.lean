-- Prove2me | solution 1 for PI.NMeasInv.UnitaryGroupMassFormula.nMeasInv_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:23:11.548696+00:00
-- url     : https://prove2.me/submissions/219595f7-b318-431c-9a09-efe65bb77f07

import Mathlib
import Definitions.hex_d4.hex_df.Def_Formalism_PeriodIntegrals_NMeasInv
import Definitions.hex_ae.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MeasureInverseContraction_RightInvOfContract
import Definitions.hex_b4.hex_9f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MeasureDecomposition_ContinuousUMatApply
import Definitions.hex_2e.hex_8d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MeasureDecomposition_HaarSub
import Definitions.hex_a2.hex_9c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MeasureDecomposition_ModOne
import Definitions.hex_76.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MeasureDecomposition_InstLeftInvMuInf
import Definitions.hex_8e.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MeasureDecomposition_InstAll
import Definitions.hex_df.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MeasureInverseContraction_Development
import Theorems.hex_59.hex_2b.Thm_PI_NMeasInv_UnitaryGroupMassFormula_finite_compact_measure
import Theorems.hex_11.hex_9a.Thm_PI_NMeasInv_UnitaryGroupMassFormula_rightInv_of
import Theorems.hex_8c.hex_81.Thm_PI_NMeasInv_UnitaryGroupMassFormula_invInv_of
import Theorems.hex_e7.hex_98.Thm_PI_NMeasInv_UnitaryGroupMassFormula_conjugation_invariant_measure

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
namespace PI.NMeasInv.UnitaryGroupMassFormula
theorem _root_.solution (hC : Contract) : Target := by
  exact ⟨finite_compact_measure, rightInv_of hC, invInv_of (rightInv_of hC), conjugation_invariant_measure⟩
end PI.NMeasInv.UnitaryGroupMassFormula
