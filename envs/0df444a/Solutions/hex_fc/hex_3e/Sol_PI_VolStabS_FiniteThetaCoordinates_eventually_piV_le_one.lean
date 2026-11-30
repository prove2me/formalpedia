-- Prove2me | solution 1 for PI.VolStabS.FiniteThetaCoordinates.eventually_piV_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:31:03.775749+00:00
-- url     : https://prove2.me/submissions/915b7624-0839-4c2f-9cf0-4c2e10431de6

import Mathlib
import Definitions.hex_7a.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_VolStabFromSWS
import Definitions.hex_37.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_FinTheta
import Theorems.hex_90.hex_2b.Thm_PI_VolStabS_FiniteThetaCoordinates_norm_le_one_iff_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS PI.VolStabS.FiniteThetaCoordinates
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain
open scoped TensorProduct
variable (F : Type) [Field F] [NumberField F]
namespace PI.VolStabS.FiniteThetaCoordinates
theorem _root_.solution (α : AF F) : ∀ᶠ v in Filter.cofinite, ‖piV F v α‖ ≤ 1 := by
  filter_upwards [α.2.2] with v hv
  exact (norm_le_one_iff_mem F v _).2 hv
end PI.VolStabS.FiniteThetaCoordinates
