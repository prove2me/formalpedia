-- Prove2me | solution 2 for PI.AprimeInfW.exp_neg_mul_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:43:49.800341+00:00
-- url     : https://prove2.me/submissions/0b21aae0-1ed2-453f-bd90-a744303e33e0

import Mathlib
import Definitions.hex_75.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PlaceCh
import Definitions.hex_09.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PsiInv
import Definitions.hex_5e.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PlaceV

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Topology Filter Metric Set Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
open scoped Matrix
variable {n : ℕ}
set_option backward.isDefEq.respectTransparency false
namespace PI.AprimeInfW
theorem _root_.solution {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    NormedSpace.exp M * NormedSpace.exp (-M) = 1 := by
  rw [← Matrix.exp_add_of_commute M (-M) (Commute.neg_right (Commute.refl M)), add_neg_cancel,
    NormedSpace.exp_zero]
end PI.AprimeInfW
