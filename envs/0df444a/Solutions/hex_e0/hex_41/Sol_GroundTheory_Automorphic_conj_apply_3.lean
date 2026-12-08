-- Prove2me | solution 3 for GroundTheory.Automorphic.conj_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:37:46.702025+00:00
-- url     : https://prove2.me/submissions/e0ee5711-d6de-4de0-86ce-ce12abefefad

import Mathlib
import Definitions.hex_2f.hex_b6.Def_GroundTheory_AutomorphicForms_QuadraticConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Module
variable (F E : Type*) [Field F] [CommRing E] [Algebra F E]
variable {F E}
variable [Algebra.IsQuadraticExtension F E]
theorem solution (x : E) : conj F E x = algebraMap F E (Algebra.trace F E x) - x := by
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
  | (try unfold conj; try unfold algebraMap; try unfold Algebra.trace; first | rfl | simp_all | ring | omega | grind | aesop)
