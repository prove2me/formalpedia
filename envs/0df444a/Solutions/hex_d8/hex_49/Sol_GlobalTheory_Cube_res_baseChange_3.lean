-- Prove2me | solution 3 for GlobalTheory.Cube.res_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:41:02.458382+00:00
-- url     : https://prove2.me/submissions/350f66e2-76dc-4f17-b833-f4617a39b1d4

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
theorem solution (A : Cube.{v} ι R) {s t : Finset ι} (h : s ⊆ t) :
    Cube.res (Cube.baseChange S A) h = (Cube.res A h).baseChange S := by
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
  | (try unfold Cube.res; try unfold Cube.baseChange; try unfold baseChange; first | rfl | ring | abel | norm_num | simp_all | grind)
