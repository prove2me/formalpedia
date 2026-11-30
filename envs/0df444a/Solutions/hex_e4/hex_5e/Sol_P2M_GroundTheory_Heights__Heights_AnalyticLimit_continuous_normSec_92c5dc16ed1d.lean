-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_continuous_normSec_92c5dc16ed1d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:25:05.633872+00:00
-- url     : https://prove2.me/submissions/0445d78b-bcbb-492a-a14a-56383104102c

import Mathlib
import Definitions.hex_8e.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETailLog
import Definitions.hex_a6.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETailMass
import Definitions.hex_f8.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StTailLogOfMass
import Definitions.hex_dd.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLemmaETailLog
import Theorems.hex_55.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_continuousAt_of_chart_6a6a74b335eb
import Theorems.hex_bf.hex_28.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_normSec_eventuallyEq_d5fd1995586b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open Filter Topology
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsSection logNormSec)
variable {D : ℕ} {X : Type*} [TopologicalSpace X]
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
theorem _root_.solution {A : FinHolAtlas D X} {L : LocPot X} {s : X → X → ℂ}
    (hL : IsPotential A L) (hs : IsSection A L s) :
    Continuous fun z => ‖s z z‖ * Real.exp (-L.φ z z) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  obtain ⟨j, hj⟩ := A.cover y
  have h : ContinuousAt (fun z => ‖s y z‖ * Real.exp (-L.φ y z)) y := by
    refine continuousAt_of_chart A (L.isOpen_U y) (L.mem_U y) j hj ?_
    have h1 := (hs.1 y j).continuousOn
    have h2 := (hL.1 y j).continuousOn
    exact h1.norm.mul (Real.continuous_exp.comp_continuousOn h2.neg)
  exact h.congr (normSec_eventuallyEq hs y).symm
end GroundTheory.Heights₂.Heights.AnalyticLimit
