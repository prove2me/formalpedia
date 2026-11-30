-- Prove2me | solution 1 for GlobalTheory.SWQ.Bd_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:58:33.946409+00:00
-- url     : https://prove2.me/submissions/67d31813-9e44-40db-a473-5d2c19206ce0

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_b5.hex_15.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RationalVectorsAdelesFundamentalDomainMassOne
import Definitions.hex_08.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RapidDecayAdelicIntegrablePeriodisationContinuouStatement
import Definitions.hex_96.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntegralAdelicVectorsCharacterOrthogonalityStatement
import Definitions.hex_42.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EqOfThetaHeisenbergTranslates

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.SWQ
namespace GlobalTheory.SWQ
theorem _root_.solution {F : Type} [Field F] {N : ℕ} (R : Type) [CommRing R] [Algebra F R] (a : Fin N → F)
    (u u' : Fin N → R) : Bd R a u u' = Bd R a u' u := by
  unfold Bd
  refine Finset.sum_congr rfl fun l _ => ?_
  ring
end GlobalTheory.SWQ
