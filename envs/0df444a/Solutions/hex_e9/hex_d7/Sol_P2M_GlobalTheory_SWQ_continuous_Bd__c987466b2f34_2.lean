-- Prove2me | solution 2 for P2M_GlobalTheory_SWQ_continuous_Bd__c987466b2f34
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:29:16.781747+00:00
-- url     : https://prove2.me/submissions/ed2bc1eb-be2c-4a6a-a923-1cdf60eff955

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_8b.hex_82.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousBdGen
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
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.SWQ
theorem solution {F : Type} [Field F] [NumberField F] {N : ℕ} (a : Fin N → F)
    (y : Fin N → AF F) : Continuous fun x => Bd (AF F) a x y := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
