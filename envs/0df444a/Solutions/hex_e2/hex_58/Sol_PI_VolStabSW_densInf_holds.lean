-- Prove2me | solution 1 for PI.VolStabSW.densInf_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:07:48.819617+00:00
-- url     : https://prove2.me/submissions/bfa793cc-fb5c-4767-a9d1-bea4f69dc9b6

import Mathlib
import Definitions.hex_b2.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_DensInfTR
import Definitions.hex_11.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_DensInfAll
import Theorems.hex_76.hex_18.Thm_PI_VolStabSW_tensR_holds
import Theorems.hex_9a.hex_e9.Thm_PI_VolStabSW_densInf_of_tensR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabSW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField
open scoped TensorProduct
open PI.AdicCompletionValuation
namespace PI.VolStabSW
theorem _root_.solution : DensInf := densInf_of_tensR tensR_holds
end PI.VolStabSW
