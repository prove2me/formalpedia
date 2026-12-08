-- Prove2me | solution 3 for GlobalTheory.Cube.termComparison_restrictScalars_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:45:16.373345+00:00
-- url     : https://prove2.me/submissions/d5bbfb59-f72d-4181-9bf8-d5a55380deee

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
variable {ι : Type} [LinearOrder ι] {R : Type u} [Ring R] {S : Type u'} [Ring S] (f : R →+* S)
omit [LinearOrder ι]
theorem solution (A : Cube.{v} ι S) (p : ℕ) (x : Cube.Term A p)
    (s : {s : Finset ι // s.card = p}) :
    (Cube.termComparison (ModuleCat.restrictScalars f) A p).hom x s = x s := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold Cube.termComparison; try unfold ModuleCat.restrictScalars; first | rfl | simp_all | ring | omega | grind | aesop)
