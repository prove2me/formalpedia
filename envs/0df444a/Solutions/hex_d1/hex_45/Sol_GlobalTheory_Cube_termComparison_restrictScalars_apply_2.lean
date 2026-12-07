-- Prove2me | solution 2 for GlobalTheory.Cube.termComparison_restrictScalars_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:08:40.453624+00:00
-- url     : https://prove2.me/submissions/bb91c0bf-7522-4d3c-b916-0cce9501466b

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
  rfl
