-- Prove2me | solution 3 for GroundTheory.Automorphic.AutomorphicForm.archQuad_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:27:33.544884+00:00
-- url     : https://prove2.me/submissions/9b2df81e-fe7b-4beb-8bc0-3d50069d293b

import Mathlib
import Definitions.hex_f2.hex_27.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchPolar
import Definitions.hex_90.hex_b3.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchHaar
import Definitions.hex_0b.hex_03.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_CartanBasis
import Definitions.hex_28.hex_15.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchBump
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix MeasureTheory Topology Filter
open scoped NumberField.AdeleRing ContDiff Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.AutomorphicForm
open scoped Classical
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
theorem solution (X : ArchMatrix K n) :
    archQuad X = ∑ v : {w : InfinitePlace K // IsReal w}, ∑ i, ∑ j, ‖entryReal i j v X‖ ^ 2 +
      ∑ v : {w : InfinitePlace K // IsComplex w}, ∑ i, ∑ j, ‖entryComplex i j v X‖ ^ 2 := by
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
  | (try unfold InfinitePlace; try unfold IsComplex; try unfold entryComplex; first | rfl | ring | abel | norm_num | simp_all | grind)
