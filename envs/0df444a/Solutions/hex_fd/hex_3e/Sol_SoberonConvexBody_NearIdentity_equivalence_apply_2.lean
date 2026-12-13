-- Prove2me | solution 2 for SoberonConvexBody.NearIdentity.equivalence_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:11.444785+00:00
-- url     : https://prove2.me/submissions/c6e5b16d-696b-4025-99c9-2c617adac278

import Mathlib
import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_c0.hex_80.Def_SoberonConvexBody_NearIdentity
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open scoped BigOperators
open Tensors
open SoberonConvexBody.NearIdentity
theorem solution (A : E4 →ₗ[Real] E4) (k : Real) (hk : k < 1)
    (hA : forall x, norm (A x-x) ≤ k*norm x) (x : E4) :
    equivalence A k hk hA x = A x := by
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
  | (try unfold equivalence; first | rfl | simp_all | ring | omega | grind | aesop)
