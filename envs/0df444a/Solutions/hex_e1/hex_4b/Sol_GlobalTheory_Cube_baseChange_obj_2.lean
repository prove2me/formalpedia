-- Prove2me | solution 2 for GlobalTheory.Cube.baseChange_obj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:58:32.487478+00:00
-- url     : https://prove2.me/submissions/02312978-9923-4532-963e-beec6f2af8ce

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
