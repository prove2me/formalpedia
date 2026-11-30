-- Prove2me | solution 1 for PI.VolStabS.densInf_of_ss
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:37:25.896131+00:00
-- url     : https://prove2.me/submissions/761dd0f4-4be0-4a99-8a50-4e9a02a0dcd3

import Mathlib
import Definitions.hex_19.hex_8c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensInfCo
import Definitions.hex_50.hex_05.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensInfFS
import Theorems.hex_63.hex_ae.Thm_PI_VolStabS_freeSurj_of
import Theorems.hex_99.hex_0e.Thm_PI_VolStabS_densInf_of_tens


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW Topology
open scoped TensorProduct
open PI.AdicCompletionValuation
namespace PI.VolStabS
theorem _root_.solution (h2 : TensR) (h3 : SemisimpleTens) : DensInf :=
  densInf_of_tens h2 (freeSurj_of h3)
end PI.VolStabS
