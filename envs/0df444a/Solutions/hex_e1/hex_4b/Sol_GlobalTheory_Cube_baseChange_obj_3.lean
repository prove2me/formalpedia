-- Prove2me | solution 3 for GlobalTheory.Cube.baseChange_obj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:58:47.229195+00:00
-- url     : https://prove2.me/submissions/a3e36e9d-5608-4e8a-ba0c-07150974faa7

import Mathlib
import Definitions.hex_59.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsIsoTermComparisonRestrictScalars
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits
universe v v' u u'
open GlobalTheory
open TensorProduct
variable {ι : Type} {R : Type u} [CommRing R]
variable (S : Type u') [CommRing S] [Algebra R S]
theorem solution (A : Cube.{v} ι R) (s : Finset ι) :
    (Cube.baseChange S A).obj s = ModuleCat.of S (S ⊗[R] A.obj s) := by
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
  | (try unfold Cube.baseChange; try unfold obj; try unfold ModuleCat.of; first | rfl | ring | abel | norm_num | simp_all | grind)
