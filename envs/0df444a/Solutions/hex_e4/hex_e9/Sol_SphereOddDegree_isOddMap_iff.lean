-- Prove2me | solution 1 for SphereOddDegree.isOddMap_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:05:33.022171+00:00
-- url     : https://prove2.me/submissions/760eae61-defd-4d48-b3f2-0da29f096fd7

import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic

set_option autoImplicit true
noncomputable section
open Metric
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} {f : C(Sphere n, Sphere n)} :
    IsOddMap f ↔ ∀ x : Sphere n, f (-x) = - f x := by
  rfl
end SphereOddDegree
