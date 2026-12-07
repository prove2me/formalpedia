-- Prove2me | solution 2 for PositivityTheory.Rg.BcB.CG.splitM_symm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:58:55.117747+00:00
-- url     : https://prove2.me/submissions/6fdd0e75-2543-4bd0-8a42-46dbc3ce2fae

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
variable {Idx : ι → Type}
theorem solution [MeasurableSpace X] (w : ι) (t : X) (z : {v // v ≠ w} → X) :
    (splitM w).symm (t, z) = splitY w t z := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
