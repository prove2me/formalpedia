-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.LocDensCorank.splitCount_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:31:58.273291+00:00
-- url     : https://prove2.me/submissions/1a2be9aa-3e3c-4dd5-8b8e-e0bcf99220ab

import Mathlib
import Definitions.hex_52.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGSTop
import Definitions.hex_24.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDensityCorank_SplitCount
import Definitions.hex_9c.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDensityCorank_ResidueEqZeroIff
import Theorems.hex_0d.hex_ce.Thm_PI_UnitaryGroupMassFormula_LocDensCorank_dens_diag_split
import Theorems.hex_cd.hex_0a.Thm_PI_UnitaryGroupMassFormula_CntFormula_adapted_coords_self_dual
import Theorems.hex_fa.hex_f4.Thm_PI_UnitaryGroupMassFormula_CntFormula_integral_split_count


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.LocDensCorank
open NumberField Formalism.MainNotions.S PI.UnitaryGroupMassFormula.CntFormula
open Classical ValuativeRel
namespace PI.UnitaryGroupMassFormula.LocDensCorank
theorem _root_.solution : SplitCount := by
  intro F E _ _ _ _ _ _ _ M hl hc ⟨e, hes⟩ V _ _ H Λ hΛ ϖ hϖ ι _ _ a hle
  have hO := PI.UnitaryGroupMassFormula.CntFormula.integral_split_count F E M.L hl e
  obtain ⟨π, Ph, hπ⟩ := PI.UnitaryGroupMassFormula.CntFormula.adapted_coords_self_dual F E M hl hc e hes V H Λ hΛ
  exact dens_diag_split F E M hl e hes hO V H Λ π Ph hπ ϖ hϖ ι a
end PI.UnitaryGroupMassFormula.LocDensCorank
