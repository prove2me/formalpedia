-- Prove2me | solution 1 for PI.OmFibreUniq.W.SdAbs.absolute_self_dual_measure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:32:44.855123+00:00
-- url     : https://prove2.me/submissions/61df1926-4bd5-4833-b40c-54c7c3099f1b

import Mathlib
import Definitions.hex_f1.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarFibreUniqueness_SmulMemHermR
import Definitions.hex_a9.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarFibreUniqueness_SdExCore
import Definitions.hex_90.hex_6b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarFibreUniqueness_SdExChar
import Definitions.hex_1e.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarFibreUniqueness_SdExAbs
import Theorems.hex_40.hex_37.Thm_PI_OmFibreUniq_W_SdAbs_absSd_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmFibreUniq PI.OmFibreUniq.W PI.OmFibreUniq.W.SdAbs
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Topology Filter NumberField IsDedekindDomain
open PI.VolStabSW.SdUniqW PI.OmFibreUniq.W.SdCore PI.OmFibreUniq.W.SdChar
open scoped ENNReal
namespace PI.OmFibreUniq.W.SdAbs
theorem _root_.solution : PI.OmFibreUniq.W.Sd.AbsSd := by
  intro F _ _ v ψ0 hψc hψa hψn hnt V _ _ _ _ _ _ _ _ _ _ B hBa hBs hBsym hBc ι _ β β' h1 h2
  exact absSd_main v B ψ0 hψc hψa hψn hnt hBa hBs hBsym hBc β β' h1 h2
end PI.OmFibreUniq.W.SdAbs
