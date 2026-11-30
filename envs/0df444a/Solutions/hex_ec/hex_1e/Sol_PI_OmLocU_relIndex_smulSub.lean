-- Prove2me | solution 1 for PI.OmLocU.relIndex_smulSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:36:32.74252+00:00
-- url     : https://prove2.me/submissions/22f36297-cdf0-4365-8783-a99d0a51a0f3

import Mathlib
import Definitions.hex_0d.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_ExistsIntSmulMemAll
import Definitions.hex_22.hex_c1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_UnifVSpec
import Definitions.hex_65.hex_ad.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_RelIndexSmulSub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.LocVol NumberField IsDedekindDomain PI.VolStabSW
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
  {W : Type} [AddCommGroup W] [Module (Fv F v) W]
namespace PI.OmLocU
theorem _root_.solution {t : Fv F v} (ht : t ≠ 0) (H G : AddSubgroup W) :
    (smulSub t H).relIndex (smulSub t G) = H.relIndex G :=
  AddSubgroup.relIndex_map_map_of_injective H G (smul_right_injective W ht)
end PI.OmLocU
