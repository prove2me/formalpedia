-- Prove2me | solution 4 for GlobalTheory.relLength_inf_eq_relLength_sup
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:37:51.125351+00:00
-- url     : https://prove2.me/submissions/c3a97a1b-94da-4bd9-9441-ee1040d323a2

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
  | (try unfold relLength; first | rfl | ring | abel | norm_num | simp_all | grind)
