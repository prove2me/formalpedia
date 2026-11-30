-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.LocDensCorank.locDensCorank_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:35:45.279709+00:00
-- url     : https://prove2.me/submissions/ff30e7e2-28d9-4ff4-8392-582b4d84028b

import Mathlib
import Definitions.hex_f2.hex_19.Def_Formalism_PeriodIntegrals_LocDensCorank
import Definitions.hex_24.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDensityCorank_SplitCount
import Definitions.hex_b3.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_EulerFactorTwo
import Definitions.hex_49.hex_c2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDensityCorank_CongruenceDensity
import Definitions.hex_0c.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDensityCorank_LocDensCorankOfCounts
import Theorems.hex_6a.hex_63.Thm_PI_UnitaryGroupMassFormula_CntFormula_locE_isUnit_or_exists_algEquiv_prod_swap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.LocDensCorank
namespace PI.UnitaryGroupMassFormula.LocDensCorank
theorem _root_.solution (hC : CongStep) (hF : FieldCount) (hS : SplitCount) :
    PI.LocDensCorank.LocDensCorank := by
  intro F E _ _ _ _ _ _ _ M hloc hchar V _ _ H Λ hsd ϖ hϖ ι _ _ A a hA hdet hcard
  rw [hC F E M V H Λ ϖ ι A a hA hdet]
  by_cases hE : ∀ x : E, x ≠ 0 → IsUnit x
  · rw [if_pos hE]
    exact hF F E M hloc hchar hE V H Λ hsd ϖ hϖ ι a hcard
  · rw [if_neg hE]
    exact hS F E M hloc hchar ((PI.UnitaryGroupMassFormula.CntFormula.locE_isUnit_or_exists_algEquiv_prod_swap M.L).resolve_left hE) V H Λ hsd ϖ hϖ ι a hcard
end PI.UnitaryGroupMassFormula.LocDensCorank
