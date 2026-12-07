-- Prove2me | solution 2 for GlobalTheory.Cube.res_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:11:52.146547+00:00
-- url     : https://prove2.me/submissions/77e88138-95b9-410f-83cf-b2966715015c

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
