-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Dense.volume_isAddHaar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T21:35:14.581046+00:00
-- url     : https://prove2.me/submissions/70ffce25-fc9f-421c-80ec-0c0fd0ca18ea

import Mathlib
import Definitions.hex_ec.hex_00.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ExistsRealStructure
import Definitions.hex_7b.hex_ac.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_SchwartzDqTendsto
import Definitions.hex_c0.hex_36.Def_Development_WeilBound_ThetaLifts_LatticeBasics_RealInvL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Dense
open scoped TensorProduct NNReal ENNReal Matrix SchwartzMap LineDeriv
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {κ : Type} [Fintype κ]
variable {F : Type} [Field F] [NumberField F]
variable (F) (κ : Type)
open scoped Classical
namespace GlobalTheory.ThK.Dbl.Dense
theorem _root_.solution [Fintype κ] : (volume : Measure (κ → mixedEmbedding.mixedSpace F)).IsAddHaarMeasure := by
  haveI : MeasurableAdd (mixedEmbedding.mixedSpace F) := ContinuousAdd.measurableAdd
  exact Measure.pi.isAddHaarMeasure _
end GlobalTheory.ThK.Dbl.Dense
