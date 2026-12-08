-- Prove2me | solution 3 for PositivityTheory.Rg.BcB.CG.splitM_symm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:59:18.059762+00:00
-- url     : https://prove2.me/submissions/a7bbd133-24aa-496d-a4ea-419c70fa0202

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold splitM; try unfold symm; try unfold splitY; first | rfl | ring | abel | norm_num | simp_all | grind)
