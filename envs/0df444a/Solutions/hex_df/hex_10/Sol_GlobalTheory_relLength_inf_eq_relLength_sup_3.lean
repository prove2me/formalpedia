-- Prove2me | solution 3 for GlobalTheory.relLength_inf_eq_relLength_sup
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:59:21.870128+00:00
-- url     : https://prove2.me/submissions/ac57f42f-c0c8-4fc3-be60-8d538fc23202

import Mathlib
import Definitions.hex_10.hex_73.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_LengthCommensurableMapIffOfInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
theorem solution (A B : Submodule R V) :
    relLength A (A ⊓ B) = relLength (A ⊔ B) B := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
