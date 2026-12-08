-- Prove2me | solution 3 for SphereOddDegree.isOddMap_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:04:08.083505+00:00
-- url     : https://prove2.me/submissions/a1b3ddf0-3206-42be-9241-559c5511e96f

import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
set_option autoImplicit true
noncomputable section
open Metric
open SphereOddDegree
theorem solution {n : ℕ} {f : C(Sphere n, Sphere n)} :
    IsOddMap f ↔ ∀ x : Sphere n, f (-x) = - f x := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold Sphere; first | tauto | simp_all | grind | aesop)
