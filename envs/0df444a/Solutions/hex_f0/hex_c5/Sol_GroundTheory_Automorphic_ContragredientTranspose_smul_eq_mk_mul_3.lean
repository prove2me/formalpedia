-- Prove2me | solution 3 for GroundTheory.Automorphic.ContragredientTranspose.smul_eq_mk_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:10:58.993179+00:00
-- url     : https://prove2.me/submissions/9c3273c0-9a8d-4e00-b9b9-9e1799bd3c78

import Mathlib
import Definitions.hex_90.hex_e1.Def_GroundTheory_AutomorphicForms_ContragredientTranspose_MatrixSimilarity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ContragredientTranspose
open Polynomial
variable {F : Type*} [Field F]
variable {q : F[X]} (hq : q ≠ 0)
omit hq
theorem solution (r : F[X]) (a : F[X] ⧸ F[X] ∙ q) :
    r • a = Submodule.Quotient.mk r * a := by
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
  | (try unfold Submodule.Quotient.mk; first | rfl | ring | abel | norm_num | simp_all | grind)
