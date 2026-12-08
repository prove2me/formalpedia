-- Prove2me | solution 2 for PositivityTheory.Rg.BcB.CG.continuous_splitY_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:40:08.260605+00:00
-- url     : https://prove2.me/submissions/4006a427-7fed-443b-9f52-6899793bed13

import Mathlib
import Definitions.hex_46.hex_0d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PActPi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
variable {ι : Type} [DecidableEq ι] {X : Type}
theorem solution [TopologicalSpace X] (w : ι) (z : {v // v ≠ w} → X) :
    Continuous fun t : X => splitY w t z := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold splitY; first | fun_prop | continuity | measurability | simp_all | aesop)
