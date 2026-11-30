-- Prove2me | solution 1 for SphereOddDegree.IsOddMap.apply_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:07:42.80411+00:00
-- url     : https://prove2.me/submissions/adbb756e-78a4-47ed-b782-f540d019e9a5

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Analysis.Normed.Module.Ball.Action
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
namespace IsOddMap
theorem _root_.solution
    {n : ℕ} {f : C(Sphere n, Sphere n)} (hf : IsOddMap f) (x : Sphere n) :
    f (-x) = - f x :=
  hf x
end IsOddMap
end SphereOddDegree
