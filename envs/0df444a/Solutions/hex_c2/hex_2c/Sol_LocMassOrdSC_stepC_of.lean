-- Prove2me | solution 1 for LocMassOrdSC.stepC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:37:31.161138+00:00
-- url     : https://prove2.me/submissions/e15caf05-5d83-4d2c-93bb-0d6e4a4e55bc

import Definitions.hex_3f.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_ContinuousHRRight
import Definitions.hex_f6.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_MeasurableConjugateCompact
import Theorems.hex_58.hex_37.Thm_LocMassOrdSC_stepC_at
import Theorems.hex_6a.hex_88.Thm_LocMassOrdSC_measConj
import Theorems.hex_41.hex_6d.Thm_LocMassOrdSC_measurable_unipotent_orbit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LocMassOrdSC
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol MeasureTheory
  NumberField IsDedekindDomain LocMassOrdW
open scoped TensorProduct Classical
namespace LocMassOrdSC
theorem _root_.solution (hE : UnipExists) (hK : KUnip) : StepC := by
  intro F E _ _ _ _ _ σ n J ψ v r P Λ μG μS μS0 y h
  exact stepC_at σ J ψ v P Λ μG μS μS0 y h (measConj σ J v Λ h.2.2.1 y) (measurable_unipotent_orbit v r)
    (hE σ J ψ v P Λ μG μS μS0 y h) (hK σ J ψ v P Λ μG μS μS0 y h)
end LocMassOrdSC
