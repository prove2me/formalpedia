-- Prove2me | solution 1 for PositivityTheory.jumpWindows.GoodInverseDenseRange.continuous_fSr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:36:39.515481+00:00
-- url     : https://prove2.me/submissions/e05254db-af29-43b9-aa7c-a36c74a37038

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_45.hex_16.Def_GroundTheory_GlobalFields_Adele_WeakApprox
import Definitions.hex_b4.hex_6f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_GoodInverseDenseRange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter BoundedContinuousFunction
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.LFun Formalism.UG Formalism.L2.Host
open PositivityTheory PositivityTheory.jumpWindows PositivityTheory.jumpWindows.GoodInverseDenseRange
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
omit [IsTotallyComplex E]
namespace PositivityTheory.jumpWindows.GoodInverseDenseRange
theorem _root_.solution (S : Finset (Pl E)) : Continuous (fSr S) := by
  refine continuous_pi fun w => ?_
  by_cases h : w ∈ S
  · have : (fun p : (v : S) → v.1.adicCompletion E => fSr S p w) = fun p => p ⟨w, h⟩ :=
      funext fun p => fSr_of_mem S p h
    rw [this]; exact continuous_apply _
  · have : (fun p : (v : S) → v.1.adicCompletion E => fSr S p w) = fun _ => 0 :=
      funext fun p => fSr_of_not_mem S p h
    rw [this]; exact continuous_const
end PositivityTheory.jumpWindows.GoodInverseDenseRange
