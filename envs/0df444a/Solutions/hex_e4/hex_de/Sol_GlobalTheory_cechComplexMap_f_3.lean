-- Prove2me | solution 3 for GlobalTheory.cechComplexMap_f
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:47:44.679661+00:00
-- url     : https://prove2.me/submissions/c0366d09-f956-42bc-a7b5-0f8172e012c0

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
variable {ι : Type} [LinearOrder ι] {R : Type u} [Ring R]
theorem solution {A B : Cube.{v} ι R} (φ : A ⟶ B) (p : ℕ) :
    (cechComplexMap φ).f p = ModuleCat.ofHom (Cube.termMap φ (p + 1)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
