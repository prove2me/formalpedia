-- Prove2me | solution 2 for SphereOddDegree.isOddMap_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:01:00.145594+00:00
-- url     : https://prove2.me/submissions/9073703e-bff8-4cfb-855a-9c4094733796

import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
set_option autoImplicit true
noncomputable section
open Metric
open SphereOddDegree
theorem solution {n : ℕ} {f : C(Sphere n, Sphere n)} :
    IsOddMap f ↔ ∀ x : Sphere n, f (-x) = - f x := by 
  first | exact Iff.rfl | rfl | simp
