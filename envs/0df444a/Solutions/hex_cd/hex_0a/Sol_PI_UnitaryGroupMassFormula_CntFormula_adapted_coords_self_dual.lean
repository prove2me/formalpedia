-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.adapted_coords_self_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:55:18.5908+00:00
-- url     : https://prove2.me/submissions/6816ba89-e100-4bd5-92e2-a32583bea4f2

import Mathlib
import Definitions.hex_23.hex_f3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGSC
import Definitions.hex_c9.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DoubleSumEqDotProduct
import Theorems.hex_a4.hex_d8.Thm_PI_UnitaryGroupMassFormula_CntFormula_coord_of_basis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open Formalism.MainNotions.S ValuativeRel Matrix
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
namespace PI.UnitaryGroupMassFormula.CntFormula
theorem _root_.solution : CoordData := by
  intro F E _ _ _ _ _ _ _ M hl _ e he V _ _ H Λ hΛ
  haveI := H.free
  haveI := H.fin
  haveI : Nontrivial E := e.toEquiv.nontrivial
  exact coord_of_basis M hl e he V H Λ hΛ (Module.finBasis E V)
end PI.UnitaryGroupMassFormula.CntFormula
